-- Prove2me | solution 1 for BackreferenceMatching.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-01T21:38:16.233245+00:00
-- url     : https://prove2.me/submissions/e80605a3-bda4-4cc9-9ed5-15387ce12b74

import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_67.hex_d4.Def_BackreferenceMatching_Hardness
import Mathlib.Data.Finset.Sort
import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_12.hex_a5.Def_BackreferenceMatching_ExpectedTime
import Mathlib.Data.Nat.Bitwise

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

/-- A store-independent upper bound on reads, used to verify fixed patterns. -/
def ReadsAtMost (e : Expr q) (k : ℕ) : Prop := ∀ ρ w σ i, Run e ρ w σ i → i ≤ k

theorem reads_letter (a : Fin q) : ReadsAtMost (.letter a) 0 := by
  intro ρ w σ i h; cases h; exact le_rfl

theorem reads_eps : ReadsAtMost (.eps : Expr q) 0 := by
  intro ρ w σ i h; cases h; exact le_rfl

theorem reads_read (x : ℕ) : ReadsAtMost (.read x : Expr q) 1 := by
  intro ρ w σ i h; cases h; exact le_rfl

theorem ReadsAtMost.capture {e : Expr q} {k : ℕ} (he : ReadsAtMost e k) (x : ℕ) :
    ReadsAtMost (.capture x e) k := by
  intro ρ w σ i h
  obtain ⟨τ,hr,_⟩ := run_capture_iff.mp h
  exact he _ _ _ _ hr

theorem ReadsAtMost.alt {e f : Expr q} {k : ℕ} (he : ReadsAtMost e k) (hf : ReadsAtMost f k) :
    ReadsAtMost (.alt e f) k := by
  intro ρ w σ i h
  rcases run_alt_iff.mp h with h | h
  · exact he _ _ _ _ h
  · exact hf _ _ _ _ h

theorem ReadsAtMost.seq {e f : Expr q} {k j : ℕ} (he : ReadsAtMost e k) (hf : ReadsAtMost f j) :
    ReadsAtMost (.seq e f) (k+j) := by
  intro ρ w σ i h
  obtain ⟨u,v,τ,r,s,h₁,h₂,_,rfl⟩ := run_seq_iff.mp h
  exact Nat.add_le_add (he _ _ _ _ h₁) (hf _ _ _ _ h₂)

theorem ReadsAtMost.star {e : Expr q} (he : ReadsAtMost e 0) : ReadsAtMost (.star e) 0 := by
  intro ρ w σ i h
  have many := run_star_iff.mp h
  clear h
  induction many with
  | nil => exact le_rfl
  | cons h _ ih => exact Nat.add_le_add (he _ _ _ _ h) ih

namespace Triangle

abbrev E := Expr 5
abbrev W := Word 5

def bits : E := .star (.alt (.letter 0) (.letter 1))
def field : E := .seq bits (.letter 2)
def fields : E := .star field
def rowEnd : E := .letter 3
def anyRows : E := .star (.seq fields rowEnd)

def captureField (x : ℕ) : E := .seq (.capture x bits) (.letter 2)
def readField (x : ℕ) : E := .seq (.read x) (.letter 2)

def selectFields : E :=
  .seq (.seq (.seq (.seq fields (captureField 0)) fields) (captureField 1)) fields

def selectRow : E := .seq selectFields rowEnd
def selectSection : E := .seq (.seq anyRows selectRow) anyRows
def edgeRow : E := .seq (.seq (readField 0) (readField 1)) rowEnd
def edgeSection : E := .seq (.seq anyRows edgeRow) anyRows
def trianglePattern : E := .seq selectSection (.seq (.letter 4) edgeSection)

theorem triangle_two_use : BoundedUse 2 trianglePattern := by
  have hb : ReadsAtMost bits 0 := ((reads_letter 0).alt (reads_letter 1)).star
  have hfields : ReadsAtMost fields 0 := (hb.seq (reads_letter 2)).star
  have he : ReadsAtMost rowEnd 0 := reads_letter 3
  have rows : ReadsAtMost anyRows 0 := (hfields.seq he).star
  have cap (x : ℕ) : ReadsAtMost (captureField x) 0 := (hb.capture x).seq (reads_letter 2)
  have ref (x : ℕ) : ReadsAtMost (readField x) 1 := (reads_read x).seq (reads_letter 2)
  have hs : ReadsAtMost selectRow 0 :=
    ((((hfields.seq (cap 0)).seq hfields).seq (cap 1)).seq hfields).seq he
  have hr : ReadsAtMost edgeRow 2 := ((ref 0).seq (ref 1)).seq he
  have h : ReadsAtMost trianglePattern 2 :=
    ((rows.seq hs).seq rows).seq ((reads_letter 4).seq ((rows.seq hr).seq rows))
  exact h (initial 5)

theorem triangle_variables : trianglePattern.variableCount = 2 := by decide

end Triangle
end BackreferenceMatching
end

section
namespace BackreferenceMatching.Triangle

def endpoints (g : InputGraph) : List (Fin g.vertices) := g.edges.flatMap (fun e => [e.1,e.2])

def active (g : InputGraph) := (endpoints g).toFinset

theorem active_bounds (g : InputGraph) : (active g).card ≤ 2*g.edges.length := by
  have len (es : List (Fin g.vertices × Fin g.vertices)) :
      (es.flatMap (fun e => [e.1,e.2])).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih,Nat.mul_succ]
  exact (List.toFinset_card_le (l := endpoints g)).trans_eq (len g.edges)

theorem active_pair (g : InputGraph) {u v : Fin g.vertices} (h : (u,v) ∈ g.edges) :
    u ∈ active g ∧ v ∈ active g := by
  simp only [active,List.mem_toFinset,endpoints,List.mem_flatMap]
  exact ⟨⟨(u,v),h,by simp⟩,⟨(u,v),h,by simp⟩⟩

theorem active_adjacent (g : InputGraph) {u v} (h : g.adjacent u v) :
    u ∈ active g ∧ v ∈ active g := by
  rcases h with h | h
  · exact active_pair g h
  · exact (active_pair g h).symm

def order (g : InputGraph) : Fin (active g).card ≃o ↥(active g) := (active g).orderIsoOfFin rfl

def original (g : InputGraph) (i : Fin (active g).card) : Fin g.vertices := (order g i).val

def label (g : InputGraph) (v : Fin g.vertices) (hv : v ∈ active g) : Fin (active g).card :=
  (order g).symm ⟨v,hv⟩

@[simp] theorem original_label (g : InputGraph) (v : Fin g.vertices) (h : v ∈ active g) :
    original g (label g v h) = v := by simp [original,label]

theorem original_injective (g : InputGraph) : Function.Injective (original g) :=
  Subtype.val_injective.comp (order g).injective

def edgeLabel (g : InputGraph) (e : {e // e ∈ g.edges}) : Fin (active g).card × Fin (active g).card :=
  (label g e.val.1 (active_pair g e.property).1,label g e.val.2 (active_pair g e.property).2)

theorem edgeLabel_injective (g : InputGraph) : Function.Injective (edgeLabel g) := by
  intro e f he
  have h₁ := congrArg (fun t => original g t.1) he
  have h₂ := congrArg (fun t => original g t.2) he
  apply Subtype.ext
  exact Prod.ext (by simpa [edgeLabel] using h₁) (by simpa [edgeLabel] using h₂)

/-- Renumber only the vertices that occur in the edge array. -/
def compact (g : InputGraph) : InputGraph where
  vertices := (active g).card
  edges := g.edges.attach.map (edgeLabel g)
  increasing := by
    intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact (order g).symm.strictMono (g.increasing p.val p.property)
  distinct := (List.nodup_attach.mpr g.distinct).map (edgeLabel_injective g)

@[simp] theorem compact_count (g : InputGraph) : (compact g).edges.length = g.edges.length := by
  simp [compact]

theorem compact_edge (g : InputGraph) (i j : Fin (active g).card) :
    (i,j) ∈ (compact g).edges ↔ (original g i,original g j) ∈ g.edges := by
  constructor
  · intro h
    obtain ⟨p,_,he⟩ := List.mem_map.mp h
    have ha := congrArg (fun e => original g e.1) he
    have hb := congrArg (fun e => original g e.2) he
    have e : p.val = (original g i,original g j) := Prod.ext (by simpa [edgeLabel] using ha) (by simpa [edgeLabel] using hb)
    exact e ▸ p.property
  · intro he
    let p : {e // e ∈ g.edges} := ⟨(original g i,original g j),he⟩
    apply List.mem_map.mpr
    refine ⟨p,List.mem_attach ..,Prod.ext ((original_injective g) ?_) ((original_injective g) ?_)⟩ <;>
      simp [edgeLabel,p]

theorem compact_adjacent (g : InputGraph) (i j : Fin (active g).card) :
    (compact g).adjacent i j ↔ g.adjacent (original g i) (original g j) :=
  or_congr (compact_edge g i j) (compact_edge g j i)

theorem compact_triangle (g : InputGraph) : (compact g).hasTriangle ↔ g.hasTriangle := by
  constructor
  · rintro ⟨i,j,k,ha,hb,hc⟩
    exact ⟨original g i,original g j,original g k,(compact_adjacent ..).mp ha,
      (compact_adjacent ..).mp hb,(compact_adjacent ..).mp hc⟩
  · rintro ⟨u,v,z,hu,hv,hz⟩
    obtain ⟨au,av⟩ := active_adjacent g hu
    have az := (active_adjacent g hv).2
    refine ⟨label g u au,label g v av,label g z az,(compact_adjacent ..).mpr ?_,
      (compact_adjacent ..).mpr ?_,(compact_adjacent ..).mpr ?_⟩ <;> simpa

end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching.Triangle

abbrev Label := List Bool
abbrev Row := List Label

/-- Equal-width little-endian names for a compressed graph. -/
def labelOf (width v : ℕ) : Label := (List.range width).map (Nat.testBit v)

theorem label_length (width v : ℕ) : (labelOf width v).length = width := by simp [labelOf]

theorem label_injective {width v u : ℕ} (hv : v < 2^width) (hu : u < 2^width)
    (he : labelOf width v = labelOf width u) : v = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < width
  · have h1 : i < (labelOf width v).length := by simpa [label_length] using h
    have h2 : i < (labelOf width u).length := by simpa [label_length] using h
    have hi := congrArg (fun l : Label => l[i]?) he
    simp only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,Option.some.injEq] at hi
    simpa [labelOf] using hi
  · have hl : 2^width ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hv.trans_le hl),Nat.testBit_lt_two_pow (hu.trans_le hl)]

def bitLetter (x : Bool) : Fin 5 := if x then 1 else 0

def bitWord (x : Label) : W := x.map bitLetter

def fieldWord (x : Label) : W := bitWord x ++ [2]

def fieldsWord (row : Row) : W := row.flatMap fieldWord

def rowWord (row : Row) : W := fieldsWord row ++ [3]

def rowsWord (rs : List Row) : W := rs.flatMap rowWord

def graphWord (ls rs : List Row) : W := rowsWord ls ++ [4] ++ rowsWord rs

/-- The three distinct terminators make separation into sections, rows, and
fields unique, including the empty row and the empty binary label. -/
inductive Token where
  | field (value : Label)
  | endRow
  | separator
  deriving DecidableEq

def tokenWord : Token → W
  | .field v => fieldWord v
  | .endRow => [3]
  | .separator => [4]

private def decodeTokens (b : Label) : W → List Token
  | [] => []
  | x::xs =>
    if x=0 then decodeTokens (false::b) xs
    else if x=1 then decodeTokens (true::b) xs
    else if x=2 then .field b.reverse :: decodeTokens [] xs
    else if x=3 then .endRow :: decodeTokens [] xs
    else .separator :: decodeTokens [] xs

private theorem decode_bits (s b : Label) (w : W) :
    decodeTokens b (bitWord s ++ w) = decodeTokens (s.reverse ++ b) w := by
  induction s generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [bitWord,bitLetter,decodeTokens,List.append_assoc] at * <;> apply ih

private theorem decode_all (ts : List Token) : decodeTokens [] (ts.flatMap tokenWord) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | field x => simp [List.flatMap_cons,tokenWord,fieldWord,List.append_assoc,decode_bits,decodeTokens,ih]
    | endRow | separator => simp [List.flatMap_cons,tokenWord,decodeTokens,ih]

theorem token_injective : Function.Injective (fun ts : List Token => ts.flatMap tokenWord) := by
  intro a b h
  simpa only [decode_all] using congrArg (decodeTokens []) h

inductive Part where
  | row (fields : Row)
  | separator
  deriving DecidableEq

def partTokens : Part → List Token
  | .row r => r.map Token.field ++ [.endRow]
  | .separator => [.separator]

private def decodeParts (r : Row) : List Token → List Part
  | [] => []
  | .field x :: xs => decodeParts (x::r) xs
  | .endRow :: xs => .row r.reverse :: decodeParts [] xs
  | .separator :: xs => .separator :: decodeParts [] xs

private theorem decode_fields (s r : Row) (ts : List Token) :
    decodeParts r (s.map Token.field ++ ts) = decodeParts (s.reverse ++ r) ts := by
  induction s generalizing r with
  | nil => rfl
  | cons x xs ih => simp [decodeParts,ih,List.append_assoc]

private theorem decode_parts (ps : List Part) : decodeParts [] (ps.flatMap partTokens) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | row r => simp [List.flatMap_cons,partTokens,List.append_assoc,decode_fields,decodeParts,ih]
    | separator => simp [List.flatMap_cons,partTokens,decodeParts,ih]

def partWord : Part → W
  | .row r => rowWord r
  | .separator => [4]

theorem parts_injective : Function.Injective (fun ps : List Part => ps.flatMap partWord) := by
  have he (ps : List Part) : ps.flatMap partWord = (ps.flatMap partTokens).flatMap tokenWord := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases p <;> simp [partWord,partTokens,tokenWord,rowWord,fieldsWord,ih,List.flatMap_map,Function.comp_def]
  intro a b h
  change a.flatMap partWord = b.flatMap partWord at h
  rw [he a,he b] at h
  simpa only [decode_parts] using congrArg (decodeParts []) (token_injective h)

private theorem split_separator {α : Type} (f : α → Part) (hf : Function.Injective f)
    (hne : ∀ x, f x ≠ .separator) (a b c d : List α)
    (he : a.map f ++ .separator :: b.map f = c.map f ++ .separator :: d.map f) : a=c ∧ b=d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil =>
      refine ⟨rfl,List.map_injective_iff.mpr hf ?_⟩
      exact (List.cons.inj he).2
    | cons x xs => simp [Ne.symm (hne x)] at he
  | cons x xs ih =>
    cases c with
    | nil => simp [hne x] at he
    | cons y ys =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at he
      obtain ⟨hr,ht⟩ := ih ys he.2
      exact ⟨by rw [hf he.1,hr],ht⟩

theorem sections_unique {a b c d : List Row} (h : graphWord a b = graphWord c d) : a=c ∧ b=d := by
  have he (l r : List Row) : graphWord l r =
      (l.map Part.row ++ .separator :: r.map Part.row).flatMap partWord := by
    simp [graphWord,rowsWord,List.flatMap_map,Function.comp_def,partWord]
  rw [he,he] at h
  exact split_separator Part.row (fun _ _ h => Part.row.inj h) (fun _ => by simp) a b c d (parts_injective h)

end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching

variable {q : ℕ}

/-- A successful run is specified by a witness, its consumed word and the
resulting store. Sequential composition pairs the two witnesses. -/
def PatternSpec {α : Type} (e : Expr q) (word : Valuation q → α → Word q) (out : Valuation q → α → Valuation q) : Prop :=
  ∀ ρ w τ, Produces e ρ w τ ↔ ∃ v, w = word ρ v ∧ τ = out ρ v

theorem PatternSpec.seq {α β : Type} {e g : Expr q} {wa : Valuation q → α → Word q} {wb : Valuation q → β → Word q}
    {sa : Valuation q → α → Valuation q} {sb : Valuation q → β → Valuation q} (ha : PatternSpec e wa sa) (hb : PatternSpec g wb sb) :
    PatternSpec (.seq e g) (fun ρ (p : α × β) => wa ρ p.1 ++ wb (sa ρ p.1) p.2)
      (fun ρ p => sb (sa ρ p.1) p.2) := by
  intro ρ w τ
  rw [produces_seq]
  constructor
  · rintro ⟨u,v,σ,hu,hv,rfl⟩
    obtain ⟨a,rfl,rfl⟩ := (ha _ _ _).mp hu
    obtain ⟨b,rfl,rfl⟩ := (hb _ _ _).mp hv
    exact ⟨(a,b),rfl,rfl⟩
  · rintro ⟨⟨a,b⟩,rfl,rfl⟩
    exact ⟨_,_,_,(ha _ _ _).mpr ⟨a,rfl,rfl⟩,(hb _ _ _).mpr ⟨b,rfl,rfl⟩,rfl⟩

theorem PatternSpec.trailing {α : Type} {e : Expr q} {w : Valuation q → α → Word q} {s : Valuation q → α → Valuation q}
    (h : PatternSpec e w s) (c : Fin q) :
    PatternSpec (.seq e (.letter c)) (fun ρ v => w ρ v ++ [c]) s := by
  intro ρ u τ
  rw [produces_seq]
  constructor
  · rintro ⟨v,z,σ,hv,hz,rfl⟩
    obtain ⟨a,rfl,rfl⟩ := (h _ _ _).mp hv
    obtain ⟨rfl,rfl⟩ := (readOnly_letter c _ _ _).mp hz
    exact ⟨a,rfl,rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨_,_,_,(h _ _ _).mpr ⟨a,rfl,rfl⟩,(readOnly_letter c _ _ _).mpr ⟨rfl,rfl⟩,rfl⟩

theorem PatternSpec.capture {α : Type} {e : Expr q} {w : Valuation q → α → Word q} {s : Valuation q → α → Valuation q}
    (h : PatternSpec e w s) (x : ℕ) :
    PatternSpec (.capture x e) w (fun ρ a => Function.update (s ρ a) x (w ρ a)) := by
  intro ρ u τ
  rw [produces_capture]
  constructor
  · rintro ⟨σ,hs,rfl⟩
    obtain ⟨a,rfl,rfl⟩ := (h _ _ _).mp hs
    exact ⟨a,rfl,rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨_,(h _ _ _).mpr ⟨a,rfl,rfl⟩,rfl⟩

theorem PatternSpec.reindex {α β : Type} {e : Expr q} {w : Valuation q → α → Word q} {s : Valuation q → α → Valuation q}
    (h : PatternSpec e w s) (f : β → α) (hf : Function.Surjective f) :
    PatternSpec e (fun ρ a => w ρ (f a)) (fun ρ a => s ρ (f a)) := by
  intro ρ u τ
  rw [h]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := hf a
    exact ⟨b,ha⟩
  · rintro ⟨b,hb⟩
    exact ⟨f b,hb⟩

def PurePattern {α : Type} (e : Expr q) (enc : α → Word q) : Prop :=
  PatternSpec e (fun _ a => enc a) (fun ρ _ => ρ)

theorem PurePattern.star {α : Type} {e : Expr q} {enc : α → Word q} (h : PurePattern e enc) :
    PurePattern (.star e) (fun xs : List α => xs.flatMap enc) := by
  intro ρ w τ
  constructor
  · rintro ⟨i,hi⟩
    have hm := run_star_iff.mp hi
    clear hi
    induction hm with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons hrun _ ih =>
      obtain ⟨a,rfl,rfl⟩ := (h _ _ _).mp ⟨_,hrun⟩
      obtain ⟨rest,rfl,rfl⟩ := ih
      exact ⟨a::rest,rfl,rfl⟩
  · rintro ⟨xs,hw,ht⟩
    subst w
    subst τ
    induction xs with
    | nil => exact ⟨0,.starZero e ρ⟩
    | cons a xs ih =>
      obtain ⟨i,hi⟩ := (h ρ (enc a) ρ).mpr ⟨a,rfl,rfl⟩
      obtain ⟨j,hj⟩ := ih
      exact ⟨i+j,.starStep hi hj⟩

end BackreferenceMatching
end

section
open scoped Computability

namespace BackreferenceMatching.Triangle

abbrev Store := Valuation 5

theorem bit_spec : PurePattern (.alt (.letter 0) (.letter 1)) (fun b => [bitLetter b]) := by
  intro ρ w τ
  have h := (readOnly_letter (0 : Fin 5)).alt (readOnly_letter 1)
  rw [h]
  constructor
  · rintro ⟨(h|h),rfl⟩
    · exact ⟨false,h,rfl⟩
    · exact ⟨true,h,rfl⟩
  · rintro ⟨b,rfl,rfl⟩
    cases b
    · exact ⟨Or.inl rfl,rfl⟩
    · exact ⟨Or.inr rfl,rfl⟩

theorem bits_spec : PurePattern bits bitWord := by
  have he : (fun xs : Label => xs.flatMap (fun b => [bitLetter b])) = bitWord := by
    funext xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simpa [bitWord] using congrArg (List.cons (bitLetter a)) ih
  rw [← he]
  exact bit_spec.star

theorem fields_spec : PurePattern fields fieldsWord := by
  have hf : PurePattern field fieldWord := PatternSpec.trailing bits_spec 2
  exact hf.star

theorem anyRows_spec : PurePattern anyRows rowsWord := by
  have hr : PurePattern (.seq fields rowEnd) rowWord := PatternSpec.trailing fields_spec 3
  exact hr.star

theorem capture_spec (x : ℕ) : PatternSpec (captureField x) (fun _ v => fieldWord v)
    (fun ρ v => Function.update ρ x (bitWord v)) := (PatternSpec.capture bits_spec x).trailing 2

theorem ref_spec (x : ℕ) : PatternSpec (readField x) (fun ρ (_ : Unit) => ρ x ++ [2]) (fun ρ _ => ρ) := by
  apply PatternSpec.trailing
  intro ρ w τ
  have hr := readOnly_ref (q := 5) x ρ w τ
  change Produces (.read x) ρ w τ ↔ w = ρ x ∧ τ = ρ at hr
  simpa using hr

structure Selection where
  leftFields : Row
  first : Label
  middle : Row
  second : Label
  suffix : Row

def Selection.row (s : Selection) : Row := s.leftFields ++ s.first :: (s.middle ++ s.second :: s.suffix)

def saved (ρ : Store) (a b : Label) := Function.update (Function.update ρ 0 (bitWord a)) 1 (bitWord b)

theorem select_spec : PatternSpec selectRow (fun _ (s : Selection) => rowWord s.row) (fun ρ s => saved ρ s.first s.second) := by
  let pack := fun s : Selection => ((((s.leftFields,s.first),s.middle),s.second),s.suffix)
  have surj : Function.Surjective pack := by
    rintro ⟨⟨⟨⟨p,a⟩,m⟩,b⟩,t⟩
    exact ⟨⟨p,a,m,b,t⟩,rfl⟩
  have h := (((((PatternSpec.seq fields_spec (capture_spec 0)).seq fields_spec).seq (capture_spec 1)).seq
    fields_spec).trailing 3).reindex pack surj
  simpa [selectRow,selectFields,rowEnd,pack,Selection.row,rowWord,fieldsWord,fieldWord,List.append_assoc,saved] using h

theorem edge_spec (ρ : Store) (x y : Label) (w : W) (τ : Store) :
    Produces edgeRow (saved ρ x y) w τ ↔ w = rowWord [x,y] ∧ τ = saved ρ x y := by
  have h := ((ref_spec 0).seq (ref_spec 1)).trailing 3
  simpa [edgeRow,rowEnd,saved,rowWord,fieldsWord,fieldWord,List.append_assoc] using h (saved ρ x y) w τ

end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching.Triangle

theorem select_section (ρ : Store) (w : W) (τ : Store) :
    Produces selectSection ρ w τ ↔ ∃ (l r : List Row) (s : Selection),
      w = rowsWord (l ++ s.row :: r) ∧ τ = saved ρ s.first s.second := by
  have h := (PatternSpec.seq anyRows_spec select_spec).seq anyRows_spec
  constructor
  · intro hv
    obtain ⟨⟨⟨l,s⟩,r⟩,hw,hs⟩ := (h _ _ _).mp hv
    exact ⟨l,r,s,by simpa [rowsWord,List.append_assoc] using hw,hs⟩
  · rintro ⟨l,r,s,hw,hs⟩
    exact (h _ _ _).mpr ⟨((l,s),r),by simpa [rowsWord,List.append_assoc] using hw,hs⟩

theorem edge_section (ρ : Store) (x y : Label) (w : W) (τ : Store) :
    Produces edgeSection (saved ρ x y) w τ ↔ ∃ l r : List Row,
      w = rowsWord (l ++ [x,y] :: r) ∧ τ = saved ρ x y := by
  constructor
  · intro h
    obtain ⟨u,v,σ,h₁,h₂,rfl⟩ := produces_seq.mp h
    obtain ⟨a,b,ξ,h₃,h₄,rfl⟩ := produces_seq.mp h₁
    obtain ⟨l,rfl,rfl⟩ := (anyRows_spec _ _ _).mp h₃
    obtain ⟨rfl,rfl⟩ := (edge_spec ρ x y _ _).mp h₄
    obtain ⟨r,rfl,rfl⟩ := (anyRows_spec _ _ _).mp h₂
    exact ⟨l,r,by simp [rowsWord,List.append_assoc],rfl⟩
  · rintro ⟨l,r,rfl,rfl⟩
    apply produces_seq.mpr
    refine ⟨rowsWord l ++ rowWord [x,y],rowsWord r,saved ρ x y,?_,?_,by simp [rowsWord,List.append_assoc]⟩
    · exact produces_seq.mpr ⟨_,_,_,(anyRows_spec _ _ _).mpr ⟨l,rfl,rfl⟩,(edge_spec ρ x y _ _).mpr ⟨rfl,rfl⟩,rfl⟩
    · exact (anyRows_spec _ _ _).mpr ⟨r,rfl,rfl⟩

private theorem split_at_member {α : Type} {x : α} (l : List α) (h : x ∈ l) :
    ∃ p s, l = p ++ x :: s := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],l,rfl⟩
    · obtain ⟨p,s,rfl⟩ := ih h
      exact ⟨a::p,s,rfl⟩

/-- A match chooses two fields of one row in the first table and verifies that
they form an entire row in the second table. -/
theorem triangle_pattern_iff (ls rs : List Row) :
    Matches trianglePattern (graphWord ls rs) ↔
      ∃ s : Selection, s.row ∈ ls ∧ [s.first,s.second] ∈ rs := by
  constructor
  · rintro ⟨τ,i,hi⟩
    obtain ⟨u,v,σ,hu,hv,hw⟩ := produces_seq.mp (show Produces trianglePattern _ _ _ from ⟨i,hi⟩)
    obtain ⟨l,r,s,rfl,rfl⟩ := (select_section _ _ _).mp hu
    obtain ⟨p,z,ξ,hp,hz,rfl⟩ := produces_seq.mp hv
    obtain ⟨rfl,rfl⟩ := (readOnly_letter (4 : Fin 5) _ _ _).mp hp
    obtain ⟨l',r',rfl,rfl⟩ := (edge_section (initial 5) s.first s.second _ _).mp hz
    have hsec := sections_unique (a := ls) (b := rs) (c := l ++ s.row :: r)
      (d := l' ++ [s.first,s.second] :: r') (by simpa [graphWord,List.append_assoc] using hw)
    rw [hsec.1,hsec.2]
    exact ⟨s,by simp,by simp⟩
  · rintro ⟨s,hs,he⟩
    obtain ⟨l,r,rfl⟩ := split_at_member ls hs
    obtain ⟨l',r',rfl⟩ := split_at_member rs he
    let σ := saved (initial 5) s.first s.second
    have ht : Produces trianglePattern (initial 5) (graphWord (l++s.row::r) (l'++[s.first,s.second]::r')) σ := by
      apply produces_seq.mpr
      refine ⟨rowsWord (l++s.row::r),[4] ++ rowsWord (l'++[s.first,s.second]::r'),σ,?_,?_,by simp [graphWord,List.append_assoc]⟩
      · exact (select_section _ _ _).mpr ⟨l,r,s,rfl,rfl⟩
      · apply produces_seq.mpr
        exact ⟨[4],_,σ,(readOnly_letter (4 : Fin 5) _ _ _).mpr ⟨rfl,rfl⟩,
          (edge_section _ _ _ _ _).mpr ⟨l',r',rfl,rfl⟩,rfl⟩
    obtain ⟨i,hi⟩ := ht
    exact ⟨σ,i,hi⟩

end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching.Triangle

def arcs (g : InputGraph) := g.edges.flatMap (fun e => [e,(e.2,e.1)])

theorem mem_arcs (g : InputGraph) (u v : Fin g.vertices) : (u,v) ∈ arcs g ↔ g.adjacent u v := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h|h)
    · exact List.mem_flatMap.mpr ⟨(u,v),h,by simp⟩
    · exact List.mem_flatMap.mpr ⟨(v,u),h,by simp⟩

def neighbors (g : InputGraph) (v : Fin g.vertices) : List (Fin g.vertices) :=
  (arcs g).filterMap (fun e => if e.1 = v then some e.2 else none)

theorem mem_neighbors (g : InputGraph) (v x : Fin g.vertices) : x ∈ neighbors g v ↔ g.adjacent v x := by
  rw [← mem_arcs]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,h⟩ := List.mem_filterMap.mp h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      change a = v at ha
      simpa only [ha,h] using hab
    · contradiction
  · intro h
    exact List.mem_filterMap.mpr ⟨(v,x),h,by simp⟩

private theorem adj_symm {g : InputGraph} {u v : Fin g.vertices} (h : g.adjacent u v) : g.adjacent v u := h.symm

private theorem adj_ne {g : InputGraph} {u v : Fin g.vertices} (h : g.adjacent u v) : u ≠ v := by
  rintro rfl
  rcases h with h|h <;> exact (lt_irrefl u) (g.increasing _ h)

def vertexRows (g : InputGraph) (name : Fin g.vertices → Label) : List Row :=
  (List.finRange g.vertices).map (fun v => (neighbors g v).map name)

def edgeRows (g : InputGraph) (name : Fin g.vertices → Label) : List Row :=
  (arcs g).map (fun e => [name e.1,name e.2])

private theorem split_mem {α : Type} {a : α} (l : List α) (ha : a ∈ l) :
    ∃ p s, l = p ++ a :: s := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨[],l,rfl⟩
    · obtain ⟨p,s,rfl⟩ := ih h
      exact ⟨x::p,s,rfl⟩

theorem selection_of_pair (l : Row) (a b : Label) (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    ∃ s : Selection, s.row = l ∧ ((s.first=a ∧ s.second=b) ∨ (s.first=b ∧ s.second=a)) := by
  obtain ⟨p,r,rfl⟩ := split_mem l ha
  rcases List.mem_append.mp hb with h|h
  · obtain ⟨p',s,rfl⟩ := split_mem p h
    exact ⟨⟨p',b,s,a,r⟩,by simp [Selection.row,List.append_assoc],Or.inr ⟨rfl,rfl⟩⟩
  · rcases List.mem_cons.mp h with h|h
    · exact False.elim (hne h.symm)
    · obtain ⟨m,s,rfl⟩ := split_mem r h
      exact ⟨⟨p,a,m,b,s⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem graph_reduction (g : InputGraph) (name : Fin g.vertices → Label) (hn : Function.Injective name) :
    Matches trianglePattern (graphWord (vertexRows g name) (edgeRows g name)) ↔ g.hasTriangle := by
  rw [triangle_pattern_iff]
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨center,_,hrow⟩ := List.mem_map.mp hs
    obtain ⟨⟨u,v⟩,huv,hpair⟩ := List.mem_map.mp he
    simp only [List.cons.injEq,and_true] at hpair
    have neighbors_of (z : Fin g.vertices) (hz : name z ∈ s.row) : g.adjacent center z := by
      rw [← hrow] at hz
      obtain ⟨t,ht,he⟩ := List.mem_map.mp hz
      rw [← hn he]
      exact (mem_neighbors ..).mp ht
    have hcu := neighbors_of u (by rw [hpair.1]; simp [Selection.row])
    have hcv := neighbors_of v (by rw [hpair.2]; simp [Selection.row])
    exact ⟨center,u,v,hcu,(mem_arcs ..).mp huv,adj_symm hcv⟩
  · rintro ⟨c,u,v,hcu,huv,hvc⟩
    let l := (neighbors g c).map name
    have hu : name u ∈ l := List.mem_map.mpr ⟨u,(mem_neighbors ..).mpr hcu,rfl⟩
    have hv : name v ∈ l := List.mem_map.mpr ⟨v,(mem_neighbors ..).mpr (adj_symm hvc),rfl⟩
    obtain ⟨s,he,h⟩ := selection_of_pair l _ _ hu hv (fun h => adj_ne huv (hn h))
    refine ⟨s,List.mem_map.mpr ⟨c,by simp,he.symm⟩,?_⟩
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact List.mem_map.mpr ⟨(u,v),(mem_arcs ..).mpr huv,by simp [h₁,h₂]⟩
    · exact List.mem_map.mpr ⟨(v,u),(mem_arcs ..).mpr (adj_symm huv),by simp [h₁,h₂]⟩

end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching.Triangle

/-- Table entry zero is empty. A new endpoint receives the next positive
number. Its original vertex identifier is used only as an address. -/
structure EndpointRanks where
  count : ℕ
  table : ℕ → ℕ

namespace EndpointRanks

def empty : EndpointRanks := ⟨0,fun _ => 0⟩

def insert (d : EndpointRanks) (v : ℕ) : EndpointRanks :=
  if d.table v=0 then ⟨d.count+1,Function.update d.table v (d.count+1)⟩ else d

def number (d : EndpointRanks) (xs : List ℕ) := xs.foldl insert d

def WellFormed (d : EndpointRanks) : Prop :=
  (∀ x, d.table x ≤ d.count) ∧
    ∀ x y, d.table x ≠ 0 → d.table x = d.table y → x=y

theorem empty_ok : WellFormed empty := by simp [WellFormed,empty]

theorem insert_ok {d : EndpointRanks} (ok : WellFormed d) (v : ℕ) : WellFormed (insert d v) := by
  obtain ⟨bound,inj⟩ := ok
  by_cases hv : d.table v=0
  · simp only [insert,hv,if_pos,WellFormed]
    constructor
    · intro x
      by_cases h : x=v
      · simp [h]
      · simpa [Function.update_of_ne h] using (bound x).trans (Nat.le_succ _)
    · intro x y hx he
      by_cases h₁ : x=v <;> by_cases h₂ : y=v
      · exact h₁.trans h₂.symm
      · simp [h₁,Function.update_of_ne h₂] at he
        have := bound y
        omega
      · simp [h₂,Function.update_of_ne h₁] at he
        have := bound x
        omega
      · simp [Function.update_of_ne h₁,Function.update_of_ne h₂] at hx he
        exact inj x y hx he
  · simpa only [insert,hv,if_false,WellFormed] using And.intro bound inj

theorem insert_present (d : EndpointRanks) (v x : ℕ) :
    (insert d v).table x ≠ 0 ↔ x=v ∨ d.table x≠0 := by
  by_cases hv : d.table v=0 <;> by_cases hx : x=v <;> simp [insert,hv,hx,Function.update_of_ne]

theorem insert_stable {d : EndpointRanks} {x : ℕ} (h : d.table x≠0) (v : ℕ) :
    (insert d v).table x = d.table x := by
  by_cases hv : d.table v=0
  · have hx : x≠v := fun e => h (e ▸ hv)
    simp [insert,hv,Function.update_of_ne hx]
  · simp [insert,hv]

theorem insert_count (d : EndpointRanks) (v : ℕ) : (insert d v).count ≤ d.count+1 := by
  unfold insert
  split <;> simp

theorem number_ok {d : EndpointRanks} (ok : WellFormed d) (xs : List ℕ) : WellFormed (number d xs) := by
  induction xs generalizing d with
  | nil => exact ok
  | cons a l ih => exact ih (insert_ok ok a)

theorem number_present (d : EndpointRanks) (xs : List ℕ) (v : ℕ) :
    (number d xs).table v ≠ 0 ↔ v ∈ xs ∨ d.table v ≠ 0 := by
  induction xs generalizing d with
  | nil => simp [number]
  | cons a l ih =>
    change (number (insert d a) l).table v ≠ 0 ↔ _
    rw [ih,insert_present,List.mem_cons]
    tauto

theorem number_count (d : EndpointRanks) (xs : List ℕ) : (number d xs).count ≤ d.count+xs.length := by
  induction xs generalizing d with
  | nil => simp [number]
  | cons a l ih =>
    have h := ih (insert d a)
    have h' := insert_count d a
    change (number (insert d a) l).count ≤ d.count + (l.length+1)
    omega

def endpoints (g : InputGraph) := g.edges.flatMap (fun e => [e.1.val,e.2.val])

theorem endpoint_count (g : InputGraph) : (endpoints g).length = 2*g.edges.length := by
  let f := fun e : Fin g.vertices × Fin g.vertices => [e.1.val,e.2.val]
  have aux (l : List (Fin g.vertices × Fin g.vertices)) : (l.flatMap f).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [f,ih,Nat.mul_succ] at *
  exact aux g.edges

/-- The one-pass numbering is injective on all endpoints and never allocates
more than twice the edge count, even if isolated vertex identifiers are huge. -/
theorem graph_ranks (g : InputGraph) :
    let d := number empty (endpoints g)
    d.count ≤ 2*g.edges.length ∧
    (∀ v, d.table v ≠ 0 ↔ v ∈ endpoints g) ∧
    (∀ u v, u ∈ endpoints g → d.table u=d.table v → u=v) := by
  intro d
  have hh := number_count empty (endpoints g)
  have ok := number_ok empty_ok (endpoints g)
  have seen (v : ℕ) : d.table v ≠ 0 ↔ v ∈ endpoints g := by
    simpa [d,empty] using number_present empty (endpoints g) v
  exact ⟨by simpa [empty,d,endpoint_count] using hh,seen,
    fun u v hu => ok.2 u v ((seen u).mpr hu)⟩

end EndpointRanks
end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching.Triangle.Buckets

abbrev Arc := ℕ × ℕ

/-- Parallel arrays for a singly linked adjacency list. Zero is the empty
head. Each directed edge allocates exactly one positive address. -/
structure Heap where
  size : ℕ
  head : ℕ → ℕ
  dest : ℕ → ℕ
  link : ℕ → ℕ

def Heap.empty : Heap := ⟨0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def Heap.push (h : Heap) (a : Arc) : Heap :=
  let j := h.size+1
  ⟨j,Function.update h.head a.1 j,Function.update h.dest j a.2,Function.update h.link j (h.head a.1)⟩

inductive Chain (h : Heap) : ℕ → List ℕ → Prop where
  | nil : Chain h 0 []
  | cons {p xs} (positive : 0 < p) (within : p ≤ h.size) (tail : Chain h (h.link p) xs) :
      Chain h p (h.dest p::xs)

theorem Chain.push {h : Heap} {p : ℕ} {xs : List ℕ} (c : Chain h p xs) (a : Arc) :
    Chain (h.push a) p xs := by
  induction c with
  | nil => exact .nil
  | @cons p xs pos fit tail ih =>
    have hne : p ≠ h.size+1 := by omega
    have lifted : Chain (h.push a) ((h.push a).link p) xs := by simpa [Heap.push,Function.update_of_ne hne] using ih
    have hfit : p ≤ (h.push a).size := fit.trans (Nat.le_succ _)
    simpa only [Heap.push,Function.update_of_ne hne] using Chain.cons pos hfit lifted

def neighbors (arcs : List Arc) (v : ℕ) : List ℕ :=
  arcs.reverse.filterMap (fun a => if a.1=v then some a.2 else none)

theorem mem_neighbors (arcs : List Arc) (v x : ℕ) : x∈neighbors arcs v ↔ (v,x)∈arcs := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_filterMap.mp h
    by_cases hv : a=v
    · subst a
      have hx : b=x := by simpa using he
      simpa [hx] using hab
    · simp [hv] at he
  · intro h
    exact List.mem_filterMap.mpr ⟨(v,x),by simpa using h,by simp⟩

def Represents (h : Heap) (arcs : List Arc) : Prop :=
  h.size=arcs.length ∧ ∀ v, Chain h (h.head v) (neighbors arcs v)

theorem empty_represents : Represents Heap.empty [] := ⟨rfl,fun _ => .nil⟩

theorem Represents.push {h : Heap} {arcs : List Arc} (rep : Represents h arcs) (a : Arc) :
    Represents (h.push a) (arcs++[a]) := by
  refine ⟨by simp [Heap.push,rep.1],?_⟩
  intro v
  have old := (rep.2 v).push a
  by_cases hv : a.1=v
  · subst v
    have next : Chain (h.push a) ((h.push a).link (h.size+1)) (neighbors arcs a.1) := by simpa [Heap.push] using old
    have node := Chain.cons (by omega : 0 < h.size+1) (le_refl (h.push a).size) next
    simpa [Heap.push,neighbors] using node
  · have vne := Ne.symm hv
    simpa [Heap.push,neighbors,hv,Function.update_of_ne vne] using old

theorem fold_represents (h : Heap) (pre todo : List Arc) (rep : Represents h pre) :
    Represents (todo.foldl Heap.push h) (pre++todo) := by
  induction todo generalizing pre h with
  | nil => simpa using rep
  | cons a todo ih => simpa [List.append_assoc] using ih (h.push a) (pre++[a]) (rep.push a)

theorem built (arcs : List Arc) : Represents (arcs.foldl Heap.push Heap.empty) arcs := by
  simpa using fold_represents Heap.empty [] arcs empty_represents

/-- The recursive functional traversal mirrors the bounded native loop.
A witness chain of length m needs precisely m pointer traversals. -/
def walk (h : Heap) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,p => if p=0 then [] else h.dest p::walk h k (h.link p)

theorem Chain.read {h : Heap} {p : ℕ} {xs : List ℕ} (c : Chain h p xs) (k : ℕ) (hk : xs.length ≤ k) :
    walk h k p=xs := by
  induction c generalizing k with
  | nil => cases k <;> simp [walk]
  | cons pos _ _ ih =>
    cases k with
    | zero => simp at hk
    | succ k => simp [walk,pos.ne',ih k (by simpa using hk)]

end BackreferenceMatching.Triangle.Buckets
end

section
-- Source: lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.
-- Apache-2.0; the import paths select this project's copy of the same machine.

/-!
IMP+: a structured while-language with scalar variables and named
arrays, given a big-step semantics indexed by a cost. It is the layer
at which the flatness of the machine is dealt with once and for all:
the compiler to machine programs lowers control flow to jumps and array
indexing to indirect addressing, and everything above IMP+ reasons
structurally.

IMP+ is the *unbounded* reference semantics: its values are natural
numbers, nothing is ever reduced modulo `2 ^ w`, and the word length
does not occur in this file at all. That is the whole point of the
pipeline — functional correctness and cost are proved on clean
natural-number arithmetic, and the word length enters exactly once, at
the boundary, through the value bound of `Bounds` and the simulation
theorem. The operators are the standard word-RAM operations at the
level of numbers: subtraction is truncated, division rounds down with
`x / 0 = 0`, the bitwise operations are those of `Nat`, and the shifts
are multiplication and division by a power of two. Six of them are
machine instructions; the other three — `or`, `xor` and `shiftr` — are
lowered by the compiler to fixed blocks of three or four instructions,
so the choice of operators here is not a choice about the machine.

Three design points carry the weight.

*Aliasing is impossible by construction.* An environment maps names to
values and names to arrays, so distinct names denote disjoint objects
and no statement anywhere in the pipeline has to reason about overlap.
This is what replaces separation logic.

*Out-of-bounds access is stuck, not defaulted.* Expression evaluation
is `Option`-valued and an out-of-range array read has no value; an
out-of-range store has no derivation. A semantics that defaulted to
zero would diverge from what the flat machine memory returns, and the
layout simulation would then be false.

*Input and output are commands.* The environment carries the two tapes
and `read`/`write` are ordinary constructs, so their cost is part of
the cost of the run and the compiled program needs neither a prologue
that copies the input into memory nor an epilogue that writes the
output out. Array lengths are not declared anywhere: they belong to the
initial environment, because the compiled machine program never
represents them — memory starts zeroed, so an array of any length is
there for free, and its length exists only to make an out-of-range
access stuck.

The cost of a derivation is the number of executed constructs, each
weighted by the size of the expressions it evaluates. Constants are
never tight anywhere in this development; this measure is chosen only
so that it is bounded below by the number of steps of the compiled
machine program divided by a program-dependent constant.

The binary operators are collected into one type `Bop` rather than
given one `Expr` constructor each: they all evaluate the same way and
compile to one block each, so a single `bin` node turns nine cases into
one everywhere downstream, and the six that are machine instructions
are told apart from the three that are lowered in exactly one place,
the compiler's `binCode`.
The nine familiar names are available as abbreviations, so `.add e f`
still writes a sum.
-/

namespace Lax808846Proofs.Imp

/-- The binary operators of IMP+, one for each of the machine's
arithmetic and bitwise instructions. -/
inductive Bop
  /-- Addition. -/
  | add
  /-- Truncated subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division, rounding down, by zero yielding zero. -/
  | div
  /-- Bitwise conjunction. -/
  | and
  /-- Bitwise disjunction. -/
  | or
  /-- Bitwise exclusive or. -/
  | xor
  /-- Left shift, that is multiplication by a power of two. -/
  | shiftl
  /-- Right shift, that is division by a power of two. -/
  | shiftr
  deriving DecidableEq, Repr

/-- The meaning of a binary operator on natural numbers. It is the
meaning of the corresponding machine instruction with the truncation
removed. -/
def Bop.apply : Bop → ℕ → ℕ → ℕ
  | add, m, n => m + n
  | sub, m, n => m - n
  | mul, m, n => m * n
  | div, m, n => m / n
  | and, m, n => Nat.land m n
  | or, m, n => Nat.lor m n
  | xor, m, n => Nat.xor m n
  | shiftl, m, n => m * 2 ^ n
  | shiftr, m, n => m / 2 ^ n

@[simp] theorem Bop.apply_add (m n : ℕ) : Bop.add.apply m n = m + n := rfl
@[simp] theorem Bop.apply_sub (m n : ℕ) : Bop.sub.apply m n = m - n := rfl
@[simp] theorem Bop.apply_mul (m n : ℕ) : Bop.mul.apply m n = m * n := rfl
@[simp] theorem Bop.apply_div (m n : ℕ) : Bop.div.apply m n = m / n := rfl
@[simp] theorem Bop.apply_and (m n : ℕ) : Bop.and.apply m n = Nat.land m n := rfl
@[simp] theorem Bop.apply_or (m n : ℕ) : Bop.or.apply m n = Nat.lor m n := rfl
@[simp] theorem Bop.apply_xor (m n : ℕ) : Bop.xor.apply m n = Nat.xor m n := rfl
@[simp] theorem Bop.apply_shiftl (m n : ℕ) : Bop.shiftl.apply m n = m * 2 ^ n := rfl
@[simp] theorem Bop.apply_shiftr (m n : ℕ) : Bop.shiftr.apply m n = m / 2 ^ n := rfl

/-- Arithmetic expressions: literals, scalar variables, array reads, and
a binary operator applied to two expressions. -/
inductive Expr
  /-- The literal `n`. -/
  | lit (n : ℕ)
  /-- The value of the scalar variable `x`. -/
  | var (x : String)
  /-- The entry of array `a` at the position given by `i`. -/
  | get (a : String) (i : Expr)
  /-- The operator `op` applied to the values of two expressions. -/
  | bin (op : Bop) (e f : Expr)

/-- The sum of two expressions. -/
abbrev Expr.add (e f : Expr) : Expr := .bin .add e f
/-- The truncated difference of two expressions. -/
abbrev Expr.sub (e f : Expr) : Expr := .bin .sub e f
/-- The product of two expressions. -/
abbrev Expr.mul (e f : Expr) : Expr := .bin .mul e f
/-- The quotient of two expressions. -/
abbrev Expr.div (e f : Expr) : Expr := .bin .div e f
/-- The bitwise conjunction of two expressions. -/
abbrev Expr.and (e f : Expr) : Expr := .bin .and e f
/-- The bitwise disjunction of two expressions. -/
abbrev Expr.or (e f : Expr) : Expr := .bin .or e f
/-- The bitwise exclusive or of two expressions. -/
abbrev Expr.xor (e f : Expr) : Expr := .bin .xor e f
/-- The first expression shifted left by the second. -/
abbrev Expr.shiftl (e f : Expr) : Expr := .bin .shiftl e f
/-- The first expression shifted right by the second. -/
abbrev Expr.shiftr (e f : Expr) : Expr := .bin .shiftr e f

@[simp] theorem Expr.add_def (e f : Expr) : Expr.add e f = .bin .add e f := rfl
@[simp] theorem Expr.sub_def (e f : Expr) : Expr.sub e f = .bin .sub e f := rfl
@[simp] theorem Expr.mul_def (e f : Expr) : Expr.mul e f = .bin .mul e f := rfl
@[simp] theorem Expr.div_def (e f : Expr) : Expr.div e f = .bin .div e f := rfl
@[simp] theorem Expr.and_def (e f : Expr) : Expr.and e f = .bin .and e f := rfl
@[simp] theorem Expr.or_def (e f : Expr) : Expr.or e f = .bin .or e f := rfl
@[simp] theorem Expr.xor_def (e f : Expr) : Expr.xor e f = .bin .xor e f := rfl
@[simp] theorem Expr.shiftl_def (e f : Expr) : Expr.shiftl e f = .bin .shiftl e f := rfl
@[simp] theorem Expr.shiftr_def (e f : Expr) : Expr.shiftr e f = .bin .shiftr e f := rfl

/-- Conditions: equality and strict order of two expressions. -/
inductive Cond
  /-- The two expressions have equal values. -/
  | eq (e f : Expr)
  /-- The first value is smaller than the second. -/
  | lt (e f : Expr)

/-- Commands: the usual structured constructs, a store into an array
cell, and the two tape operations. -/
inductive Com
  /-- Do nothing. -/
  | skip
  /-- Assign the value of `e` to the scalar variable `x`. -/
  | assign (x : String) (e : Expr)
  /-- Store the value of `e` into array `a` at position `i`. -/
  | store (a : String) (i e : Expr)
  /-- Run `c`, then `d`. -/
  | seq (c d : Com)
  /-- Run `c` or `d` according to the condition. -/
  | ite (b : Cond) (c d : Com)
  /-- Run the body while the condition holds. -/
  | while (b : Cond) (c : Com)
  /-- Read the next number of the input into the scalar variable `x`. -/
  | read (x : String)
  /-- Write the value of `e` to the output. -/
  | write (e : Expr)

/-- An environment: the value of every scalar variable, the contents of
every array, and the two tapes. Distinct names are distinct objects, so
no two names can alias. -/
structure Env where
  /-- The value of each scalar variable. -/
  vars : String → ℕ
  /-- The contents of each array. -/
  arrs : String → List ℕ
  /-- The input not yet read. -/
  inp : List ℕ
  /-- The output written so far. -/
  out : List ℕ

/-- The environment with the scalar variable `x` set to `v`. -/
def Env.setVar (σ : Env) (x : String) (v : ℕ) : Env :=
  { σ with vars := fun y => if y = x then v else σ.vars y }

/-- The environment with position `i` of array `a` set to `v`. -/
def Env.setArr (σ : Env) (a : String) (i v : ℕ) : Env :=
  { σ with arrs := fun b => if b = a then (σ.arrs a).set i v else σ.arrs b }

/-- The value of an expression, or `none` if an array is read out of
range. -/
def Expr.eval : Expr → Env → Option ℕ
  | lit n, _ => some n
  | var x, σ => some (σ.vars x)
  | get a i, σ => (i.eval σ).bind fun k => (σ.arrs a)[k]?
  | bin op e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => op.apply m n

/-- The size of an expression, which is what evaluating it costs. -/
def Expr.size : Expr → ℕ
  | lit _ => 1
  | var _ => 1
  | get _ i => i.size + 1
  | bin _ e f => e.size + f.size + 1

/-- Whether a condition holds, or `none` if an array is read out of
range. -/
def Cond.eval : Cond → Env → Option Bool
  | eq e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => m == n
  | lt e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => decide (m < n)

/-- The size of a condition, which is what evaluating it costs. -/
def Cond.size : Cond → ℕ
  | eq e f => e.size + f.size + 1
  | lt e f => e.size + f.size + 1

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

/-- The initial environment on input `x`: every scalar zero, the array
`a` holding `ext a` zeros, nothing written yet. The array lengths are
chosen by whoever uses the simulation theorem: an array costs nothing,
since the machine's memory starts zeroed, and the lengths exist only to
make an out-of-range access stuck. -/
def initEnv (ext : String → ℕ) (x : List ℕ) : Env where
  vars := fun _ => 0
  arrs := fun a => List.replicate (ext a) 0
  inp := x
  out := []

end Lax808846Proofs.Imp
end

section
-- Source: lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.
-- Apache-2.0; the import paths select this project's copy of the same machine.

/-!
The no-overflow side of the pipeline.

The machine reduces every value it produces modulo `2 ^ w`; IMP+ does
not. The two therefore agree exactly when no value of the IMP+ run
reaches `2 ^ w`, and that is the only extra obligation the pipeline
asks of its users. This file says what "no value of the run reaches
`B`" means, in the form the simulation consumes and the reasoning layer
can compose.

The bound is threaded through the big-step derivation. `Expr.evalB B`
is expression evaluation that additionally gets stuck as soon as some
value it produces reaches `B` — not only the value of the whole
expression, but the value of every subexpression, since `sub`, `div`,
the bitwise operators and the right shift can all return a small value
from large arguments, and the machine truncates the arguments too.
`BigStepB B` is then the big-step semantics driven by `Expr.evalB B`,
with the same constructors, the same costs and the same shape; it is a
refinement of `BigStep`, not a competitor to it, and `BigStepB.bigStep`
projects one to the other.

This is one derivation carrying two facts, which is what makes the
reasoning layer cheap: a Hoare-style rule proved for `BigStepB`
establishes cost and boundedness at once, and the plain semantics is
recovered by projection wherever functional correctness is argued.

Values that enter the run from the input tape are not produced by any
expression, so they are bounded separately, by `Env.InpBounded`; this
is the hypothesis that becomes "every entry of the input fits into a
word" at the boundary, where the concept's admissible sets already
carry conditions of that shape.
-/

namespace Lax808846Proofs.Imp

/-- The value `v`, or `none` when `v` does not fit below `B`. -/
def fit (B v : ℕ) : Option ℕ := if v < B then some v else none

theorem fit_eq_some {B v u : ℕ} : fit B v = some u ↔ u = v ∧ v < B := by
  constructor
  · intro h
    by_cases hv : v < B
    · rw [fit, if_pos hv] at h
      exact ⟨(Option.some.inj h).symm, hv⟩
    · rw [fit, if_neg hv] at h; exact absurd h (by simp)
  · rintro ⟨rfl, h⟩; rw [fit, if_pos h]

theorem fit_self {B v : ℕ} (h : v < B) : fit B v = some v := by rw [fit, if_pos h]

/-! ### Bounded evaluation -/

/-- Expression evaluation that also refuses every value reaching `B`.
Every subexpression is checked, not only the outermost one, because the
machine truncates the arguments of an operator as well as its
result. -/
def Expr.evalB (B : ℕ) : Expr → Env → Option ℕ
  | lit n, _ => fit B n
  | var x, σ => fit B (σ.vars x)
  | get a i, σ => (i.evalB B σ).bind fun k => ((σ.arrs a)[k]?).bind (fit B)
  | bin op e f, σ =>
      (e.evalB B σ).bind fun m => (f.evalB B σ).bind fun n => fit B (op.apply m n)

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

/-- Condition evaluation with the same bound on the two operands. -/
def Cond.evalB (B : ℕ) : Cond → Env → Option Bool
  | eq e f, σ => (e.evalB B σ).bind fun m => (f.evalB B σ).map fun n => m == n
  | lt e f, σ => (e.evalB B σ).bind fun m => (f.evalB B σ).map fun n => decide (m < n)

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

/-! ### The input tape -/

/-- Every number still on the input tape of `σ` is below `B`. Values
read from the tape are the only ones a run produces that no expression
evaluated, so they are the only ones needing a bound of their own. -/
def Env.InpBounded (B : ℕ) (σ : Env) : Prop := ∀ v ∈ σ.inp, v < B

/-! ### The bounded big-step semantics -/

/-- `BigStepB B c σ σ' k`: the big-step semantics of `Imp`, driven by
bounded evaluation. A derivation is a derivation of `BigStep` in which
every value produced by an expression is below `B`. -/
inductive BigStepB (B : ℕ) : Com → Env → Env → ℕ → Prop
  /-- `skip` changes nothing. -/
  | skip {σ : Env} : BigStepB B .skip σ σ 1
  /-- An assignment evaluates its expression and updates the
  variable. -/
  | assign {σ : Env} {x : String} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
      BigStepB B (.assign x e) σ (σ.setVar x v) (1 + e.size)
  /-- A store evaluates position and value and updates the array; it
  requires the position to be in range. -/
  | store {σ : Env} {a : String} {i e : Expr} {k v : ℕ}
      (hi : i.evalB B σ = some k) (he : e.evalB B σ = some v)
      (hk : k < (σ.arrs a).length) :
      BigStepB B (.store a i e) σ (σ.setArr a k v) (1 + i.size + e.size)
  /-- Costs of a sequence add up. -/
  | seq {c d : Com} {σ σ' σ'' : Env} {k k' : ℕ} :
      BigStepB B c σ σ' k → BigStepB B d σ' σ'' k' →
      BigStepB B (.seq c d) σ σ'' (k + k')
  /-- A conditional whose condition holds runs its first branch. -/
  | ite_true {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.evalB B σ = some true) (hc : BigStepB B c σ σ' k) :
      BigStepB B (.ite b c d) σ σ' (1 + b.size + k)
  /-- A conditional whose condition fails runs its second branch. -/
  | ite_false {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.evalB B σ = some false) (hd : BigStepB B d σ σ' k) :
      BigStepB B (.ite b c d) σ σ' (1 + b.size + k)
  /-- A loop whose condition holds runs its body once and then again. -/
  | while_true {b : Cond} {c : Com} {σ σ' σ'' : Env} {k k' : ℕ}
      (hb : b.evalB B σ = some true) (hc : BigStepB B c σ σ' k)
      (hw : BigStepB B (.while b c) σ' σ'' k') :
      BigStepB B (.while b c) σ σ'' (1 + b.size + k + k')
  /-- A loop whose condition fails does nothing. -/
  | while_false {b : Cond} {c : Com} {σ : Env} (hb : b.evalB B σ = some false) :
      BigStepB B (.while b c) σ σ (1 + b.size)
  /-- A read takes the next number off the input. -/
  | read {σ : Env} {x : String} {v : ℕ} {rest : List ℕ} (h : σ.inp = v :: rest) :
      BigStepB B (.read x) σ { σ.setVar x v with inp := rest } 1
  /-- A write appends the value of its expression to the output. -/
  | write {σ : Env} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
      BigStepB B (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size)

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
-- Source: lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.
-- Apache-2.0; the import paths select this project's copy of the same machine.

/-!
The compiler from IMP+ to word-machine programs.

Its whole content is the memory layout, because the machine has no
structure at all: cells addressed by number, an instruction per cell
transfer, absolute jumps. Three regions, all at statically known
addresses since the machine's memory starts empty
(`Lax808846.Ram.initState`):

* cells `0 … temps+1` hold temporaries, one per nesting depth of the
  expression being evaluated plus the two the deepest one needs beside
  it;
* cell `temps + 2 + i` holds the `i`-th scalar variable;
* cell `temps + 2 + p + j + q * i` holds entry `i` of the `j`-th array,
  where `p` is the number of scalars and `q` the number of arrays.

The arrays are *interleaved* rather than laid out in blocks. Their
lengths are not known to the compiler, so blocks would start at
addresses known only at run time; striding by the number of arrays keeps
every address an affine function of the index with statically known
coefficients, at the price of one multiplication per access and a factor
`q` of address space. Address space is nearly free: there is no space
measure, and the only cost is that the word length has to be large
enough to address the last cell, which is what `Layout.span` measures.

Jump targets are absolute, so the compiler takes the address at which
the block it emits will be placed, and the length of a block has to be
known before it is emitted. `size` computes it, and `compile_length`
says the two agree.

### Depths

An expression compiled at depth `d` leaves its value *in cell `d`*, and
may use the cells from `d` upwards. It uses `d + 1` for whichever
operand it compiles second, and the three operators that are not machine
instructions use `d + 2` as well, because both operands have to stay
live while the intermediate `b ∧ c` or `2 ^ c` is formed. `Expr.Ok`
demands `d < L.temps` of every node that has a subexpression, so a
compiled expression writes only cells `d … L.temps + 1` — which is why
the layout reserves `L.temps + 2` cells rather than `L.temps`, and why
every layout literal downstream keeps the `temps` it always had.

The operands of a binary operator are compiled at consecutive depths,
the second operand first: `f` into cell `d`, then `e` into cell `d + 1`,
which cannot disturb cell `d`, and then one block reading `d + 1` and
`d`. Six of the nine operators are machine instructions and their block
is that one instruction; `or`, `xor` and `shiftr` are lowered to the
three- and four-instruction blocks the concept's notes tabulate, whose
correctness is the three identities of `Machine.lean`. This is what
`binCode` is, and it is the only place in the pipeline where the difference
between the reference language's operators and the machine's shows.

Conditions leave *zero exactly when they hold* in cell `0`, so both are
followed by the same `jzero 0`; truncated subtraction is what makes this
possible without a comparison instruction, and it is the reason the
model keeps monus.
-/

namespace Lax808846Proofs.Compile

open Lax808846.Ram Lax808846Proofs.Imp

/-! ### Layouts -/

/-- A memory layout: the scalar names and the array names it can
address, and the number of temporary cells reserved below them. The
cells actually reserved for temporaries are `temps + 2`; see the depth
discipline above. -/
structure Layout where
  /-- The scalar variables, in the order of their cells. -/
  scalars : List String
  /-- The arrays, in the order of their cells. -/
  arrays : List String
  /-- The nesting depth of expressions the layout admits; the cells
  `0 … temps + 1` are the temporaries. -/
  temps : ℕ

/-- The cell holding the scalar variable `x`. -/
def Layout.varAddr (L : Layout) (x : String) : ℕ :=
  L.temps + 2 + L.scalars.idxOf x

/-- The cell holding entry `0` of the array `a`. -/
def Layout.arrBase (L : Layout) (a : String) : ℕ :=
  L.temps + 2 + L.scalars.length + L.arrays.idxOf a

/-- The cell holding entry `i` of the array `a`. -/
def Layout.arrAddr (L : Layout) (a : String) (i : ℕ) : ℕ :=
  L.arrBase a + L.arrays.length * i

/-- One past every cell the layout addresses, when every index stays
below `B`. -/
def Layout.span (L : Layout) (B : ℕ) : ℕ :=
  L.temps + 2 + L.scalars.length + L.arrays.length * B

/-- The layout runs on words of length `w` when values stay below `B`:
the values fit into a word, and so does every cell the layout
addresses. This is the whole of the word-length hypothesis of the
simulation theorem; it is where the model's `% 2 ^ w` is paid for, and
it is stated as an explicit inequality against `2 ^ w`, as everything
about word lengths in this development is. -/
structure Layout.FitsWords (L : Layout) (B w : ℕ) : Prop where
  /-- The bound admits at least the values `0` and `1`, which the
  compiled comparisons need. -/
  one_lt : 1 < B
  /-- Every value the run produces is a word. -/
  bound : B ≤ 2 ^ w
  /-- Every cell the layout addresses is a word. -/
  span : L.span B ≤ 2 ^ w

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

/-! ### The block of a binary operator

Six of the nine operators are machine instructions; the other three are
the blocks of the concept's notes. All of them read the second operand
from cell `d + 1` and the first from cell `d`, and leave the result in
cell `d`; the lowered ones use cell `d + 2` as scratch, and `xor` uses
cell `d` itself for the intermediate `b ∨ c`, which is why it needs no
further cell. -/

/-- The instructions computing `op` of the cells `d + 1` and `d` into
cell `d`. -/
def binCode : Bop → ℕ → Program
  | .add, d => [.add d (d + 1) d]
  | .sub, d => [.sub d (d + 1) d]
  | .mul, d => [.mul d (d + 1) d]
  | .div, d => [.div d (d + 1) d]
  | .and, d => [.and d (d + 1) d]
  | .shiftl, d => [.shiftl d (d + 1) d]
  | .or, d => [.and (d + 2) (d + 1) d, .sub (d + 2) d (d + 2), .add d (d + 1) (d + 2)]
  | .xor, d =>
      [.and (d + 2) (d + 1) d, .sub d d (d + 2), .add d (d + 1) d, .sub d d (d + 2)]
  | .shiftr, d => [.set (d + 2) 1, .shiftl (d + 2) (d + 2) d, .div d (d + 1) (d + 2)]

/-- The length of `binCode`. -/
def binLen : Bop → ℕ
  | .or => 3
  | .xor => 4
  | .shiftr => 3
  | _ => 1

@[simp] theorem binCode_length (op : Bop) (d : ℕ) : (binCode op d).length = binLen op := by
  cases op <;> rfl

theorem binLen_le_four (op : Bop) : binLen op ≤ 4 := by cases op <;> simp [binLen]

/-! ### Code -/

/-- The code turning the index of an entry of `a`, held in the
temporary `d`, into the address of that entry, left in `d`. Cell
`d + 1` is scratch. -/
def Layout.idxCode (L : Layout) (a : String) (d : ℕ) : Program :=
  [.set (d + 1) L.arrays.length, .mul d d (d + 1),
    .set (d + 1) (L.arrBase a), .add d d (d + 1)]

/-- The length of `Layout.idxCode`. -/
def Layout.idxLen (_L : Layout) : ℕ := 4

/-- The constant of the simulation theorem: the compiled program takes
at most this many machine steps per unit of IMP+ cost. It depends
neither on the layout — an array access is four instructions whatever
the number of arrays — nor on the program, the input or the word
length; it is a function of the layout only because every statement
downstream writes it as one. Nothing about it is tight: what forces it
up to ten is the equality condition, which compiles both differences of
its operands, each of which may be a variable read, two instructions
against one unit of IMP+ cost. -/
def Layout.const (_L : Layout) : ℕ := 10

/-- The code evaluating `e` into the temporary `d`, using the
temporaries from `d` upwards. -/
def compileExpr (L : Layout) : Expr → ℕ → Program
  | .lit n, d => [.set d n]
  | .var x, d => [.set d (L.varAddr x), .load d d]
  | .get a i, d => compileExpr L i d ++ L.idxCode a d ++ [.load d d]
  | .bin op e f, d => compileExpr L f d ++ compileExpr L e (d + 1) ++ binCode op d

/-- The number of instructions of `compileExpr`. -/
def esize (L : Layout) : Expr → ℕ
  | .lit _ => 1
  | .var _ => 2
  | .get _ i => esize L i + L.idxLen + 1
  | .bin op e f => esize L f + esize L e + binLen op

/-- The arithmetic expression that is zero exactly when the condition
holds. Truncated subtraction is what makes both conditions expressible,
and it is why the machine needs no comparison instruction; compiling a
condition is then compiling this expression, and the `jzero` that
follows needs to know nothing else. -/
def condExpr : Cond → Expr
  | .eq e f => .bin .add (.bin .sub e f) (.bin .sub f e)
  | .lt e f => .bin .sub (.lit 1) (.bin .sub f e)

/-- The code leaving zero in the temporary `d` exactly when `b`
holds. -/
def compileCond (L : Layout) (b : Cond) (d : ℕ) : Program :=
  compileExpr L (condExpr b) d

/-- The number of instructions of `compileCond`. -/
def bsize (L : Layout) (b : Cond) : ℕ := esize L (condExpr b)

/-- The number of instructions of `compile`. -/
def size (L : Layout) : Com → ℕ
  | .skip => 0
  | .assign _ e => esize L e + 2
  | .store _ i e => esize L i + L.idxLen + esize L e + 1
  | .seq c d => size L c + size L d
  | .ite b c d => bsize L b + 1 + size L d + 1 + size L c
  | .while b c => bsize L b + 2 + size L c + 1
  | .read _ => 1
  | .write e => esize L e + 1

/-- The code running `c`, laid out at address `a`. -/
def compile (L : Layout) : Com → ℕ → Program
  | .skip, _ => []
  | .assign x e, _ => compileExpr L e 0 ++ [.set 1 (L.varAddr x), .store 1 0]
  | .store a i e, _ =>
      compileExpr L i 0 ++ L.idxCode a 0 ++ compileExpr L e 1 ++ [.store 0 1]
  | .seq c d, a => compile L c a ++ compile L d (a + size L c)
  | .ite b c d, a =>
      compileCond L b 0 ++ [.jzero 0 (a + bsize L b + 1 + size L d + 1)] ++
        compile L d (a + bsize L b + 1) ++
        [.jump (a + bsize L b + 1 + size L d + 1 + size L c)] ++
        compile L c (a + bsize L b + 1 + size L d + 1)
  | .while b c, a =>
      compileCond L b 0 ++
        [.jzero 0 (a + bsize L b + 2), .jump (a + bsize L b + 2 + size L c + 1)] ++
        compile L c (a + bsize L b + 2) ++ [.jump a]
  | .read x, _ => [.read (L.varAddr x)]
  | .write e, _ => compileExpr L e 0 ++ [.write 0]

/-- The whole machine program for `c`: its code, then a halt. -/
def compileProgram (L : Layout) (c : Com) : Program :=
  compile L c 0 ++ [.halt]

/-! ### Compilability -/

/-- `e` can be compiled by `L` at depth `d`: every name it mentions is
in the layout, and the temporaries it uses are there. -/
def Expr.Ok (L : Layout) : Expr → ℕ → Prop
  | .lit _, _ => True
  | .var x, _ => x ∈ L.scalars
  | .get a i, d => a ∈ L.arrays ∧ Expr.Ok L i d ∧ d < L.temps
  | .bin _ e f, d => Expr.Ok L f d ∧ Expr.Ok L e (d + 1) ∧ d < L.temps

/-- `b` can be compiled by `L` at depth `d`. -/
def Cond.Ok (L : Layout) (b : Cond) (d : ℕ) : Prop := Expr.Ok L (condExpr b) d

/-- `c` can be compiled by `L`. -/
def Com.Ok (L : Layout) : Com → Prop
  | .skip => True
  | .assign x e => x ∈ L.scalars ∧ Expr.Ok L e 0
  | .store a i e => a ∈ L.arrays ∧ Expr.Ok L i 0 ∧ Expr.Ok L e 1 ∧ 0 < L.temps
  | .seq c d => Com.Ok L c ∧ Com.Ok L d
  | .ite b c d => Cond.Ok L b 0 ∧ Com.Ok L c ∧ Com.Ok L d
  | .while b c => Cond.Ok L b 0 ∧ Com.Ok L c
  | .read x => x ∈ L.scalars
  | .write e => Expr.Ok L e 0 ∧ 0 < L.temps

/-! ### The equations of `Ok`

A definition written by pattern matching gets its equation lemmas —
and, with them, the `splitter` of its match — only when something first
asks for them, and they are created *in the module that asks*. Checking
a concrete program against `Ok` is `simp [Com.Ok, Cond.Ok, Expr.Ok]`,
and every consumer of this kit does it, so without the three lemmas
below the first consumer creates the equations; a consumer in another
package then holds declarations named under `Lax808846Proofs`, which the
archive's namespace rule rejects. Asking here, where the definitions
live, is enough: a later `simp [Com.Ok]` anywhere finds the equations
among its imports and creates nothing.

The splitters carry the names `compileExpr.match_1` and `size.match_1`
rather than `Expr.Ok`'s and `Com.Ok`'s, because Lean shares one matcher
between all matches of the same shape and those two came first.

The statements themselves are the trivial cases of `Ok`, which is all
that is wanted from them; only the `simp` in the proof matters. -/

theorem Expr.ok_lit (L : Layout) (n d : ℕ) : Expr.Ok L (.lit n) d := by
  simp [Expr.Ok]

theorem Cond.ok_iff (L : Layout) (b : Cond) (d : ℕ) :
    Cond.Ok L b d ↔ Expr.Ok L (condExpr b) d := by
  simp [Cond.Ok]

theorem Com.ok_skip (L : Layout) : Com.Ok L .skip := by
  simp [Com.Ok]

/-! ### Code lengths

Block lengths are what the absolute jump targets are computed from, so
the emitted code has to have the length `size` predicted, whatever
address it is emitted at. -/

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

/-! ### The layout is injective

Distinct names, and distinct entries of an array, get distinct cells;
temporaries are below everything else. This is the only place where the
interleaving of the arrays has to be argued: the entry `i` of the `j`-th
array sits at `j + q * i`, and `j < q` recovers both `j` and `i` from
that number as its remainder and quotient. -/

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

/-! ### Conditions under the bound

`condExpr` computes with differences of the two operands only, so it
stays below the bound as soon as the operands do — with the single
exception of the literal `1` of `lt`, which is why `FitsWords` asks for
`1 < B`. -/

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

/-- When the text is short, a polynomial-time fallback fits the exponential
pattern budget without allocating exponentially many addressable cells. -/
theorem short_text_budget {s n : ℕ} (hs : 1 ≤ s) (hn : n ≤ 2^(s^2)) (p d : ℕ) :
    (s+1)^p * (n+1)^d ≤ 2^((p+2*d)*s^2) := by
  have hs' : s ≤ s^2 := by simpa [pow_two] using Nat.mul_le_mul_left s hs
  have h₁ : s+1 ≤ 2^(s^2) :=
    (Nat.lt_two_pow_self (n := s)).trans_le (Nat.pow_le_pow_right (by decide) hs')
  have h₂ : n+1 ≤ 2^(2*s^2) := calc
    n+1 ≤ 2^(s^2)+2^(s^2) := by
      have : 0 < 2^(s^2) := by positivity
      omega
    _ = 2^(s^2+1) := by rw [pow_succ]; omega
    _ ≤ 2^(2*s^2) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    (s+1)^p * (n+1)^d ≤ (2^(s^2))^p * (2^(2*s^2))^d :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h₁ p) (Nat.pow_le_pow_left h₂ d)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; ring

theorem long_text_table_fits {s n : ℕ} (h : s^2 ≤ logFactor n) (c : ℕ) :
    2^(c*s^2) < 2^(wordBits c n) := by
  apply Nat.pow_lt_pow_right (by decide)
  unfold wordBits
  have hpos : 0 < logFactor n := by simp [logFactor]
  nlinarith [Nat.mul_le_mul_left c h]

end BackreferenceMatching
end

section
namespace BackreferenceMatching.Triangle.Buckets

variable {α β : Type}

def Cycle3 (arcs : List (α × α)) : Prop :=
  ∃ u v z, (u,v)∈arcs ∧ (v,z)∈arcs ∧ (z,u)∈arcs

def Occurs (arcs : List (α × α)) (x : α) : Prop :=
  ∃ e∈arcs, x=e.1 ∨ x=e.2

def rename (f : α → β) (arcs : List (α × α)) := arcs.map (fun e => (f e.1,f e.2))

theorem cycle_rename (f : α → β) (arcs : List (α × α))
    (inj : ∀ x y, Occurs arcs x → Occurs arcs y → f x=f y → x=y) :
    Cycle3 (rename f arcs) ↔ Cycle3 arcs := by
  constructor
  · rintro ⟨x,y,z,xy,yz,zx⟩
    obtain ⟨⟨a,b⟩,hab,ab⟩ := List.mem_map.mp xy
    obtain ⟨⟨c,d⟩,hcd,cd⟩ := List.mem_map.mp yz
    obtain ⟨⟨e,g⟩,heg,eg⟩ := List.mem_map.mp zx
    have t₁ := Prod.mk.inj ab
    have t₂ := Prod.mk.inj cd
    have t₃ := Prod.mk.inj eg
    have bc : b=c := inj _ _ ⟨_,hab,Or.inr rfl⟩ ⟨_,hcd,Or.inl rfl⟩ (t₁.2.trans t₂.1.symm)
    have de : d=e := inj _ _ ⟨_,hcd,Or.inr rfl⟩ ⟨_,heg,Or.inl rfl⟩ (t₂.2.trans t₃.1.symm)
    have ga : g=a := inj _ _ ⟨_,heg,Or.inr rfl⟩ ⟨_,hab,Or.inl rfl⟩ (t₃.2.trans t₁.1.symm)
    subst c; subst e; subst g
    exact ⟨a,b,d,hab,hcd,heg⟩
  · rintro ⟨a,b,c,ab,bc,ca⟩
    exact ⟨f a,f b,f c,List.mem_map.mpr ⟨_,ab,rfl⟩,List.mem_map.mpr ⟨_,bc,rfl⟩,
      List.mem_map.mpr ⟨_,ca,rfl⟩⟩

def word (R d : ℕ) (es : List Arc) : W :=
  graphWord ((List.range R).map (fun v => (neighbors es v).map (labelOf d)))
    (es.map (fun a => [labelOf d a.1,labelOf d a.2]))

theorem word_iff (R d : ℕ) (es : List Arc) (fits : R ≤ 2^d)
    (bound : ∀ e∈es, e.1 < R ∧ e.2 < R) (symm : ∀ x y, (x,y)∈es → (y,x)∈es)
    (distinct : ∀ x y, (x,y)∈es → x≠y) :
    Matches trianglePattern (word R d es) ↔ Cycle3 es := by
  rw [word,triangle_pattern_iff]
  have inj {a b : ℕ} (ha : a < R) (hb : b < R) : labelOf d a=labelOf d b → a=b :=
    label_injective (ha.trans_le fits) (hb.trans_le fits)
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨c,_,hrow⟩ := List.mem_map.mp hs
    obtain ⟨⟨u,v⟩,huv,hpair⟩ := List.mem_map.mp he
    simp only [List.cons.injEq,and_true] at hpair
    have hx (a : ℕ) (ha : a < R) (h : labelOf d a∈s.row) : (c,a)∈es := by
      rw [←hrow] at h
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
      have cab := (mem_neighbors ..).mp hb
      exact inj (bound _ cab).2 ha eq ▸ cab
    have cu := hx u (bound _ huv).1 (by rw [hpair.1]; simp [Selection.row])
    have cv := hx v (bound _ huv).2 (by rw [hpair.2]; simp [Selection.row])
    exact ⟨c,u,v,cu,huv,symm _ _ cv⟩
  · rintro ⟨c,u,v,cu,uv,vc⟩
    let row := (neighbors es c).map (labelOf d)
    have hu : labelOf d u∈row := List.mem_map.mpr ⟨u,(mem_neighbors ..).mpr cu,rfl⟩
    have hv : labelOf d v∈row := List.mem_map.mpr ⟨v,(mem_neighbors ..).mpr (symm _ _ vc),rfl⟩
    have ne : labelOf d u≠labelOf d v := fun h => distinct _ _ uv (inj (bound _ uv).1 (bound _ uv).2 h)
    obtain ⟨s,he,hpair⟩ := selection_of_pair row _ _ hu hv ne
    refine ⟨s,List.mem_map.mpr ⟨c,List.mem_range.mpr (bound _ cu).1,he.symm⟩,?_⟩
    rcases hpair with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact List.mem_map.mpr ⟨(u,v),uv,by simp [h₁,h₂]⟩
    · exact List.mem_map.mpr ⟨(v,u),symm _ _ uv,by simp [h₁,h₂]⟩

def rankTable (g : InputGraph) := EndpointRanks.number EndpointRanks.empty (EndpointRanks.endpoints g)
def rank (g : InputGraph) (x : Fin g.vertices) := (rankTable g).table x.val

private theorem registered (g : InputGraph) (x : Fin g.vertices) (hx : Occurs (arcs g) x) :
    x.val∈EndpointRanks.endpoints g := by
  obtain ⟨⟨a,b⟩,hab,hx⟩ := hx
  have adj := (mem_arcs ..).mp hab
  rcases adj with edge|edge <;> rcases hx with rfl|rfl
  all_goals exact List.mem_flatMap.mpr ⟨_,edge,by simp⟩

theorem rank_injective (g : InputGraph) (u v : Fin g.vertices)
    (hu : Occurs (arcs g) u) (he : rank g u=rank g v) : u=v :=
  Fin.ext ((EndpointRanks.graph_ranks g).2.2 u.val v.val (registered g u hu) he)

theorem rank_bound (g : InputGraph) (x : Fin g.vertices) : rank g x ≤ 2*g.edges.length := by
  have ok := EndpointRanks.number_ok EndpointRanks.empty_ok (EndpointRanks.endpoints g)
  exact (ok.1 x.val).trans (EndpointRanks.graph_ranks g).1

def rankedArcs (g : InputGraph) := rename (rank g) (arcs g)
def rankedWord (g : InputGraph) :=
  word (2*g.edges.length+1) (logFactor (2*g.edges.length)) (rankedArcs g)

/-- The ordering produced by pointer insertion and first-occurrence
numbering suffices; isolated vertices allocate no table rows. -/
theorem ranked_correct (g : InputGraph) : Matches trianglePattern (rankedWord g) ↔ g.hasTriangle := by
  have bounds (e : Arc) (he : e∈rankedArcs g) : e.1 < 2*g.edges.length+1 ∧ e.2 < 2*g.edges.length+1 := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp he
    exact ⟨Nat.lt_succ_of_le (rank_bound g a),Nat.lt_succ_of_le (rank_bound g b)⟩
  have symm (a b : ℕ) (he : (a,b)∈rankedArcs g) : (b,a)∈rankedArcs g := by
    obtain ⟨⟨x,y⟩,h,eq⟩ := List.mem_map.mp he
    have t := Prod.mk.inj eq
    exact List.mem_map.mpr ⟨(y,x),(mem_arcs ..).mpr ((mem_arcs ..).mp h).symm,Prod.ext t.2 t.1⟩
  have diff (a b : ℕ) (he : (a,b)∈rankedArcs g) : a≠b := by
    obtain ⟨⟨x,y⟩,h,eq⟩ := List.mem_map.mp he
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq
    intro same
    have e := rank_injective g x y ⟨_,h,Or.inl rfl⟩ (eq₁.trans (same.trans eq₂.symm))
    subst y
    rcases (mem_arcs ..).mp h with edge|edge <;> exact (lt_irrefl x) (g.increasing _ edge)
  unfold rankedWord
  rw [word_iff _ _ _ (by have := scale_fits (2*g.edges.length); omega) bounds symm diff]
  rw [rankedArcs,cycle_rename _ _ (fun u v hu _ => rank_injective g u v hu)]
  simp only [Cycle3,InputGraph.hasTriangle,mem_arcs]

end BackreferenceMatching.Triangle.Buckets
end

section
namespace BackreferenceMatching.Triangle

open scoped BigOperators

private theorem arcs_length (g : InputGraph) : (arcs g).length = 2*g.edges.length := by
  let f := fun e : Fin g.vertices × Fin g.vertices => [e,(e.2,e.1)]
  have aux (es : List (Fin g.vertices × Fin g.vertices)) : (es.flatMap f).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons a es ih => simp [f,ih,Nat.mul_succ] at *
  exact aux g.edges

private theorem neighbors_sum (g : InputGraph) : ∑ v, (neighbors g v).length = 2*g.edges.length := by
  let fiber := fun (es : List (Fin g.vertices × Fin g.vertices)) (v : Fin g.vertices) =>
    es.filterMap (fun e => if e.1=v then some e.2 else none)
  have aux (es : List (Fin g.vertices × Fin g.vertices)) : ∑ v, (fiber es v).length = es.length := by
    induction es with
    | nil => simp [fiber]
    | cons a es ih =>
      have next (v : Fin g.vertices) : (fiber (a::es) v).length =
          (if v=a.1 then 1 else 0) + (fiber es v).length := by
        by_cases h : a.1=v
        · subst v; simp [fiber,Nat.add_comm]
        · simp [fiber,h,Ne.symm h]
      simp only [next,Finset.sum_add_distrib,ih,List.length_cons]
      simp [Nat.add_comm]
  exact (aux (arcs g)).trans (arcs_length g)

theorem row_length {α : Type} (names : α → Label) (d : ℕ) (h : ∀ a, (names a).length=d)
    (r : List α) : (rowWord (r.map names)).length = r.length*(d+1)+1 := by
  have aux (r : List α) : (fieldsWord (r.map names)).length = r.length*(d+1) := by
    induction r with
    | nil => simp [fieldsWord]
    | cons a r ih =>
      change ((fieldWord (names a)) ++ fieldsWord (r.map names)).length = (r.length+1)*(d+1)
      simp [fieldWord,bitWord,h,ih,Nat.add_mul]; omega
  simp [rowWord,aux]

/-- Each oriented edge occurs once in the adjacency table and once in the
two-field edge table. All row terminators and the section separator are counted. -/
theorem graph_length (g : InputGraph) (names : Fin g.vertices → Label) (d : ℕ) (h : ∀ v, (names v).length=d) :
    (graphWord (vertexRows g names) (edgeRows g names)).length =
      g.vertices+6*g.edges.length*(d+1)+2*g.edges.length+1 := by
  have left : (rowsWord (vertexRows g names)).length = 2*g.edges.length*(d+1)+g.vertices := by
    change (((List.finRange g.vertices).map (fun v => (neighbors g v).map names)).flatMap rowWord).length = _
    simp only [List.length_flatMap,List.map_map,Function.comp_def,row_length names d h]
    rw [← Fin.sum_univ_def]
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,neighbors_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  have right : (rowsWord (edgeRows g names)).length = 2*g.edges.length*(2*(d+1)+1) := by
    have eq (e : Fin g.vertices × Fin g.vertices) : (rowWord [names e.1,names e.2]).length = 2*(d+1)+1 :=
      row_length names d h [e.1,e.2]
    let es := arcs g
    have aux (ls : List (Fin g.vertices × Fin g.vertices)) :
        (rowsWord (ls.map (fun e => [names e.1,names e.2]))).length = ls.length*(2*(d+1)+1) := by
      induction ls with
      | nil => simp [rowsWord]
      | cons e ls ih =>
        change (rowWord [names e.1,names e.2] ++ rowsWord (ls.map _)).length = _
        rw [List.length_append,eq,ih,List.length_cons]
        ring
    simpa [edgeRows,es,arcs_length] using aux es
  simp only [graphWord,List.length_append,List.length_singleton,left,right]
  ring

/-- The compact graph yields a binary encoding whose length depends only on
the number of edges, also when the input declares many isolated vertices. -/
theorem compact_instance (g : InputGraph) :
    ∃ w : W, (Matches trianglePattern w ↔ g.hasTriangle) ∧
      w.length ≤ 6*g.edges.length*(logFactor (2*g.edges.length)+1)+4*g.edges.length+1 := by
  let c := compact g
  let d := logFactor (2*g.edges.length)
  let name := fun v : Fin c.vertices => labelOf d v.val
  have hn : c.vertices ≤ 2*g.edges.length := active_bounds g
  have hm : c.edges.length = g.edges.length := compact_count g
  have hx : 2*g.edges.length < 2^d := by have := scale_fits (2*g.edges.length); dsimp [d]; omega
  have inj : Function.Injective name := by
    intro u v h
    exact Fin.ext (label_injective ((u.isLt.trans_le hn).trans hx) ((v.isLt.trans_le hn).trans hx) h)
  refine ⟨_,(graph_reduction c name inj).trans (compact_triangle g),?_⟩
  rw [graph_length c name d (fun v => label_length d v.val),hm]
  dsimp [d]
  omega

end BackreferenceMatching.Triangle
end

section
namespace BackreferenceMatching.Triangle.Buckets

private theorem sum_range_list (R : ℕ) (f : ℕ → ℕ) :
    ((List.range R).map f).sum=∑ v ∈ Finset.range R, f v := by
  induction R with
  | zero => simp
  | succ R ih => simp [List.range_succ,ih,Finset.sum_range_succ]

private theorem degree_sum (R : ℕ) (es : List Arc) (bounds : ∀ e∈es, e.1 < R) :
    (∑ v ∈ Finset.range R, (neighbors es v).length)=es.length := by
  induction es with
  | nil => simp [neighbors]
  | cons a es ih =>
    have step (v : ℕ) : (neighbors (a::es) v).length =
        (neighbors es v).length+(if v=a.1 then 1 else 0) := by
      by_cases h : a.1=v
      · subst v; simp [neighbors]
      · simp [neighbors,h,Ne.symm h]
    have old := ih (fun e he => bounds e (.tail _ he))
    have hmem := Finset.mem_range.mpr (bounds a (.head _))
    simp [step,Finset.sum_add_distrib,hmem,old]

theorem encoded_length (R d : ℕ) (es : List Arc) (bounds : ∀ e∈es, e.1 < R) :
    (word R d es).length = R+3*es.length*(d+1)+es.length+1 := by
  have fieldLen (row : List ℕ) : (rowWord (row.map (labelOf d))).length=row.length*(d+1)+1 :=
    row_length (labelOf d) d (label_length d) row
  have rows : (rowsWord ((List.range R).map (fun v => (neighbors es v).map (labelOf d)))).length=
      es.length*(d+1)+R := by
    simp only [rowsWord,List.length_flatMap,List.map_map,Function.comp_def,fieldLen,sum_range_list]
    rw [Finset.sum_add_distrib,←Finset.sum_mul,degree_sum _ _ bounds]
    simp
  have edges (ls : List Arc) : (rowsWord (ls.map (fun a => [labelOf d a.1,labelOf d a.2]))).length =
    ls.length*(2*(d+1)+1) := by
    induction ls with
    | nil => simp [rowsWord]
    | cons a ls ih =>
      have len : (rowWord [labelOf d a.1,labelOf d a.2]).length=2*(d+1)+1 := fieldLen [a.1,a.2]
      change (rowWord [labelOf d a.1,labelOf d a.2]++rowsWord (ls.map _)).length=(ls.length+1)*_
      rw [List.length_append,len,ih]; ring
  simp only [word,graphWord,List.length_append,rows,edges,List.length_singleton]
  ring

theorem ranked_arcs_length (g : InputGraph) : (rankedArcs g).length=2*g.edges.length := by
  have len (es : List (Fin g.vertices × Fin g.vertices)) :
      (es.flatMap (fun e => [e,(e.2,e.1)])).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons a es ih => simp [ih,Nat.mul_succ]
  simpa only [rankedArcs,rename,List.length_map,arcs] using len g.edges

theorem ranked_length (g : InputGraph) :
    (rankedWord g).length=6*g.edges.length*(logFactor (2*g.edges.length)+1)+4*g.edges.length+2 := by
  have bound (e : Arc) (he : e∈rankedArcs g) : e.1 < 2*g.edges.length+1 := by
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp he
    exact Nat.lt_succ_of_le (rank_bound g u)
  rw [rankedWord,encoded_length _ _ _ bound,ranked_arcs_length]
  ring

theorem edge_bound (g : InputGraph) : g.edges.length ≤ g.vertices^2 := by
  have h := Finset.card_le_univ g.edges.toFinset
  simpa [List.toFinset_card_of_nodup g.distinct,pow_two] using h

end BackreferenceMatching.Triangle.Buckets
end

section
namespace BackreferenceMatching

/-- The word-encoding logarithm admits a uniform bound by every positive
real power. This permits explicit exponent slack in both reductions. -/
theorem logFactor_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, (logFactor n : ℝ) ≤ C*((n:ℝ)+2)^ε := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos := mul_pos hε ht
  obtain ⟨C,hC⟩ := exists_nat_gt (1+1/(ε*Real.log 2))
  refine ⟨C,?_⟩
  intro n
  let N : ℝ := (n:ℝ)+2
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk : (2:ℝ)^(Nat.log2 (n+2)) ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.log2_self_le (n := n+2) (by omega)
  have hl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hl
  have hlog : Real.log N ≤ N^ε/ε := Real.log_le_rpow_div (by linarith) hε
  have hpow := Real.one_le_rpow hN hε.le
  have hsmall : (Nat.log2 (n+2):ℝ) ≤ N^ε/(ε*Real.log 2) := by
    apply (le_div_iff₀ hpos).mpr
    have hmul := mul_le_mul_of_nonneg_right hl hε.le
    have hlast := (le_div_iff₀ hε).mp hlog
    nlinarith
  change ((1+Nat.log2 (n+2):ℕ):ℝ) ≤ C*N^ε
  push_cast
  calc
    1+(Nat.log2 (n+2):ℝ) ≤ N^ε+N^ε/(ε*Real.log 2) := add_le_add hpow hsmall
    _ = (1+1/(ε*Real.log 2))*N^ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (by positivity)

theorem polylog_rpow (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ n : ℕ, (logFactor n : ℝ)^j ≤ C*((n:ℝ)+2)^ε := by
  cases j with
  | zero =>
    refine ⟨1,?_⟩
    intro n
    simpa using Real.one_le_rpow (x := (n:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hε.le
  | succ j =>
    let r : ℝ := (j+1:ℕ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨C,hC⟩ := logFactor_rpow (div_pos hε hr)
    refine ⟨C^(j+1),?_⟩
    intro n
    have h := pow_le_pow_left₀ (show 0 ≤ (logFactor n:ℝ) by positivity) (hC n) (j+1)
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at h
    have en : ε/r*((j+1:ℕ):ℝ) = ε := div_mul_cancel₀ ε (ne_of_gt hr)
    rw [en] at h
    simpa using h

def squareLogDimension (n : ℕ) := (logFactor n)^2

/-- One explicit superlogarithmic dimension suffices for the OV hypothesis. -/
theorem squareLog_superlogarithmic : Superlogarithmic squareLogDimension := by
  intro c
  refine ⟨2^c,?_⟩
  intro n hn
  have h : c ≤ Nat.log2 (n+2) := (Nat.le_log2 (n := n+2) (by omega)).mpr (by omega)
  have hc : c ≤ logFactor n := by unfold logFactor; omega
  simpa [squareLogDimension,pow_two] using Nat.mul_le_mul_right (logFactor n) hc

end BackreferenceMatching
end

section
namespace BackreferenceMatching

/-- The physical address space of a logarithmic-word guest is bounded by
an explicit polynomial in its own size parameter. -/
theorem word_capacity_le (a n : ℕ) : 2^(wordBits a n) ≤ (2*(n+2))^(a+1) := by
  have small := Nat.log2_self_le (n := n+2) (by omega)
  have cap : 2^(logFactor n) ≤ 2*(n+2) := by
    rw [logFactor,pow_add,pow_one]
    exact Nat.mul_le_mul_left 2 small
  unfold wordBits
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left cap _

/-- Fixed powers of the logarithmic overhead of a reduction can be absorbed
into an arbitrarily small positive increase of the running-time exponent. -/
theorem reduction_rpow (A j : ℕ) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ n : ℕ,
      ((A:ℝ)*((n:ℝ)+2)*(logFactor n:ℝ)^j)^r ≤ C*((n:ℝ)+2)^(r+δ) := by
  obtain ⟨D,hD⟩ := polylog_rpow j (div_pos hd hr)
  obtain ⟨C,hC⟩ := exists_nat_gt (((A:ℝ)*D)^r)
  refine ⟨C,?_⟩
  intro n
  let N : ℝ := (n:ℝ)+2
  have hN : 0 < N := by dsimp [N]; positivity
  have size : (A:ℝ)*N*(logFactor n:ℝ)^j ≤ ((A:ℝ)*D)*N^(1+δ/r) := by
    rw [Real.rpow_add hN,Real.rpow_one]
    calc
      _ ≤ (A:ℝ)*N*(D*N^(δ/r)) := mul_le_mul_of_nonneg_left (hD n) (by positivity)
      _ = _ := by ring
  have step := Real.rpow_le_rpow (by positivity) size hr.le
  have power : (1+δ/r)*r=r+δ := by rw [add_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt hr)]
  conv_rhs at step => rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hN.le,power]
  exact step.trans (mul_le_mul_of_nonneg_right hC.le (by positivity))

/-- Version allowing both preparation time and a constant slowdown in the
matched program. Input construction and the delegated computation are charged
at the same final exponent. -/
theorem reduction_time (A j B : ℕ) {r δ : ℝ} (hr : 1 ≤ r) (hd : 0 < δ) :
    ∃ C : ℕ, ∀ n : ℕ, let N : ℝ := (n:ℝ)+2
      let size := (A:ℝ)*N*(logFactor n:ℝ)^j
      size + B*size^r ≤ C*N^(r+δ) := by
  obtain ⟨D,hD⟩ := reduction_rpow A j (r := 1) (by norm_num) hd
  obtain ⟨E,hE⟩ := reduction_rpow A j (r := r) (by linarith) hd
  refine ⟨D+B*E,?_⟩
  intro n N sz
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase : sz ≤ (D:ℝ)*N^(r+δ) := by
    have h : sz ≤ (D:ℝ)*N^(1+δ) := by simpa only [Real.rpow_one] using hD n
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity))
  have hs : sz^r ≤ (E:ℝ)*N^(r+δ) := hE n
  push_cast
  calc
    _ ≤ (D:ℝ)*N^(r+δ)+B*((E:ℝ)*N^(r+δ)) :=
      add_le_add hbase (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = _ := by ring

end BackreferenceMatching
end

section
namespace BackreferenceMatching

open scoped BigOperators

/-- Projecting a uniform draw onto fewer low bits preserves its uniform law.
The statement is pointwise in the continuation cost, so it applies equally to
each finite horizon in the definition of expected decision time. -/
theorem mean_low_bits {small large : ℕ} (h : small ≤ large) (f : Fin (2^small) → ℝ) :
    (∑ b : Fin (2^large), f ⟨b.val % (2^small),Nat.mod_lt _ (by positivity)⟩) / (2:ℝ)^large =
    (∑ b : Fin (2^small), f b) / (2:ℝ)^small := by
  let s := 2^small
  have hs : 0 < s := by dsimp [s]; positivity
  let F := fun n : ℕ => f ⟨n % s,Nat.mod_lt _ hs⟩
  have block (r : ℕ) :
      ∑ j ∈ Finset.range (s*r), F j = (r:ℝ)*∑ j ∈ Finset.range s, F j := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih]
      have hperiod (j : ℕ) : F (s*r+j) = F j := by
        dsimp [F]
        simp [Nat.add_mod]
      simp only [hperiod,Nat.cast_succ]
      ring
  let t := 2^(large-small)
  have hlen : s*t = 2^large := by dsimp [s,t]; rw [← pow_add]; congr 1; omega
  have total : (∑ b : Fin (2^large), F b.val) = (t:ℝ) * ∑ b : Fin s, F b.val := by
    rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,← hlen]
    exact block t
  have base : (∑ b : Fin s, F b.val) = ∑ b : Fin s, f b := by
    apply Finset.sum_congr rfl
    intro b _
    change f (⟨b.val % s,Nat.mod_lt _ hs⟩ : Fin s) = f b
    apply congrArg f
    apply Fin.ext
    exact Nat.mod_eq_of_lt b.isLt
  have hden : (2:ℝ)^large = (t:ℝ)*(2:ℝ)^small := by
    calc
      (2:ℝ)^large = ((2^large : ℕ):ℝ) := by norm_num
      _ = ((s*t : ℕ):ℝ) := by rw [hlen]
      _ = _ := by simp [s,mul_comm]
  change (∑ b : Fin (2^large), F b.val) / _ = _
  rw [total,base,hden]
  have ht : (t:ℝ) ≠ 0 := by dsimp [t]; positivity
  have hpow : (2:ℝ)^small ≠ 0 := by positivity
  field_simp <;> rfl

end BackreferenceMatching
end

section
namespace BackreferenceMatching.Expected

open Lax808846.Ram

/-- A deterministic section of a random word-RAM run, with explicit fetches
in the actual (already relocated) program. -/
inductive Prefix (p : RandomProgram) (w : ℕ) : State → ℕ → State → Prop
  | nil (s) : Prefix p w s 0 s
  | cons {s t u i k} (fetch : p[s.pc]? = some (.ordinary i)) (step : i.effect w s = some t)
      (rest : Prefix p w t k u) : Prefix p w s (k+1) u

theorem Prefix.truncated_le {p : RandomProgram} {w k : ℕ} {s u : State}
    (run : Prefix p w s k u) {T : ℝ} (bound : ∀ h, truncatedTime p w h u ≤ T) :
    ∀ h, truncatedTime p w h s ≤ (k:ℝ)+T := by
  have hT : 0 ≤ T := bound 0
  induction run with
  | nil s => simpa using bound
  | @cons s t u i k hf hs rest ih =>
    intro h
    cases h with
    | zero => change 0 ≤ _; positivity
    | succ h =>
      simp only [truncatedTime,hf,hs,Option.elim_some,Nat.cast_succ]
      linarith [ih bound h]

/-- Reachability starting from a specified subprogram entry state. -/
inductive Reach (p : RandomProgram) (w : ℕ) : State → State → Prop
  | nil (s) : Reach p w s s
  | cons {s t u} (b : Fin (2^w)) (step : randomStep p w s b = some t) (rest : Reach p w t u) :
      Reach p w s u

theorem Reach.trans {p : RandomProgram} {w : ℕ} {s t u : State}
    (h : Reach p w s t) (h' : Reach p w t u) : Reach p w s u := by
  induction h with
  | nil => exact h'
  | cons b step _ ih => exact .cons b step (ih h')

theorem from_start {p : RandomProgram} {w : ℕ} {x : List ℕ} {s : State} :
    Reach p w (initState x) s ↔ RandomReach p w x s := by
  constructor
  · intro h
    have aux {t u} (r : Reach p w t u) (hr : RandomReach p w x t) : RandomReach p w x u := by
      induction r with
      | nil => exact hr
      | cons b step _ ih => exact ih (.next hr b step)
    exact aux h .start
  · intro h
    induction h with
    | start => exact .nil _
    | next _ b st ih => exact ih.trans (.cons b st (.nil _))

def Terminal (p : RandomProgram) (w : ℕ) (s : State) : Prop :=
  ∃ b : Fin (2^w), randomStep p w s b = none

theorem Prefix.terminal_reachable {p : RandomProgram} {w k : ℕ} {s u : State}
    (run : Prefix p w s k u) {v : State} (reach : Reach p w s v) (halt : Terminal p w v) :
    Reach p w u v := by
  induction run with
  | nil => exact reach
  | cons hf hs rest ih =>
    cases reach with
    | nil =>
      obtain ⟨b,h⟩ := halt
      simp [randomStep,hf,hs] at h
    | cons b st tail =>
      simp [randomStep,hf,hs] at st
      subst_vars
      exact ih tail

/-- Preprocessing contributes its full deterministic time and preserves the
zero-error answer for every terminal branch of the randomized suffix. -/
theorem decision_after_prefix {p : RandomProgram} {w k : ℕ} {x : List ℕ} {s : State}
    (run : Prefix p w (initState x) k s) {claim : Prop} {T : ℝ}
    (correct : ∀ u, Reach p w s u → Terminal p w u → CorrectBit claim u.out)
    (bound : ∀ h, truncatedTime p w h s ≤ T) : ExpectedDecision p w x claim ((k:ℝ)+T) :=
  ⟨fun u hr h => correct u (run.terminal_reachable (from_start.mpr hr) h) h,run.truncated_le bound⟩

end BackreferenceMatching.Expected
end

section
namespace BackreferenceMatching.Expected

open Lax808846.Ram
open scoped BigOperators

noncomputable def transitionTime (p : RandomProgram) (w : ℕ) (s : State) (f : State → ℝ) : ℝ :=
  match p[s.pc]? with
  | none => 0
  | some (.ordinary i) => 1+(i.effect w s).elim 0 f
  | some (.draw i) => 1+(∑ b : Fin (2^w), f
      {s with pc := s.pc+1,mem := setCell w s.mem i b.val})/(2:ℝ)^w

theorem time_nonneg (p : RandomProgram) (w h : ℕ) (s : State) : 0 ≤ truncatedTime p w h s := by
  induction h generalizing s with
  | zero => exact le_rfl
  | succ h ih =>
    change 0 ≤ transitionTime p w s (truncatedTime p w h)
    cases hf : p[s.pc]? with
    | none => simp [transitionTime,hf]
    | some op =>
      cases op with
      | ordinary op =>
        cases he : op.effect w s with
        | none => simp [transitionTime,hf,he]
        | some t =>
          simpa only [transitionTime,hf,he,Option.elim_some] using
            add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (ih t)
      | draw i =>
        simp only [transitionTime,hf]
        exact add_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg (fun _ _ => ih _)) (by positivity))

theorem transition_mono (p : RandomProgram) (w : ℕ) (s : State) {f g : State → ℝ}
    (h : ∀ u, f u ≤ g u) : transitionTime p w s f ≤ transitionTime p w s g := by
  cases hf : p[s.pc]? with
  | none => simp [transitionTime,hf]
  | some op =>
    cases op with
    | ordinary op =>
      cases he : op.effect w s with
      | none => simp [transitionTime,hf,he]
      | some t => simpa [transitionTime,hf,he] using h t
    | draw i =>
      simp only [transitionTime,hf]
      exact add_le_add (le_refl (1:ℝ))
        (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (by positivity))

theorem time_succ (p : RandomProgram) (w h : ℕ) (s : State) :
    truncatedTime p w h s ≤ truncatedTime p w (h+1) s := by
  induction h generalizing s with
  | zero => exact time_nonneg _ _ _ _
  | succ h ih => exact transition_mono p w s ih

theorem time_mono (p : RandomProgram) (w : ℕ) (s : State) {h k : ℕ} (h₀ : h≤k) :
    truncatedTime p w h s ≤ truncatedTime p w k s :=
  (monotone_nat_of_le_succ (fun j => time_succ p w j s)) h₀

/-- A deterministic block contributes exactly one unit per executed native instruction. -/
theorem Prefix.time_add {p : RandomProgram} {w k : ℕ} {s u : State}
    (run : Prefix p w s k u) (h : ℕ) :
    truncatedTime p w (k+h) s = (k:ℝ) + truncatedTime p w h u := by
  induction run with
  | nil => simp
  | @cons s t u i k hf hs rest ih =>
    rw [show k+1+h=(k+h)+1 by omega]
    simp only [truncatedTime,hf,hs,Option.elim_some,Nat.cast_add,Nat.cast_one]
    linarith

theorem Prefix.time_le {p : RandomProgram} {w k h : ℕ} {s u : State}
    (run : Prefix p w s k u) :
    truncatedTime p w h s ≤ (k:ℝ)+truncatedTime p w h u :=
  (time_mono p w s (show h ≤ k+h by omega)).trans_eq (run.time_add h)

theorem Prefix.time_step_le {p : RandomProgram} {w k h : ℕ} {s u : State}
    (run : Prefix p w s (k+1) u) :
    truncatedTime p w (h+1) s ≤ ((k+1:ℕ):ℝ)+truncatedTime p w h u :=
  (time_mono p w s (show h+1 ≤ (k+1)+h by omega)).trans_eq (run.time_add h)

/-- A physical random draw followed by deterministic masking has the guest
word distribution for every continuation and at every finite horizon. -/
theorem draw_block_le {p : RandomProgram} {small large h cell cost : ℕ} (hwidth : small≤large)
    (s : State) (fetch : p[s.pc]? = some (.draw cell)) (next : Fin (2^small) → ℝ)
    (bound : ∀ b : Fin (2^large), ∃ k u,
      Prefix p large {s with pc := s.pc+1,mem := setCell large s.mem cell b.val} k u ∧
        k≤cost ∧ truncatedTime p large h u ≤ next ⟨b.val%2^small,Nat.mod_lt _ (by positivity)⟩) :
    truncatedTime p large (h+1) s ≤ 1+cost+
      (∑ v : Fin (2^small), next v)/(2:ℝ)^small := by
  rw [truncatedTime,fetch]
  have each (b : Fin (2^large)) :
      truncatedTime p large h {s with pc := s.pc+1,mem := setCell large s.mem cell b.val} ≤
        (cost:ℝ)+next ⟨b.val%2^small,Nat.mod_lt _ (by positivity)⟩ := by
    obtain ⟨k,u,run,hk,hu⟩ := bound b
    exact run.time_le.trans (add_le_add (by exact_mod_cast hk) hu)
  have sums := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin (2^large)))) => each b)
  have denom : 0 < (2:ℝ)^large := by positivity
  have quot := div_le_div_of_nonneg_right sums denom.le
  rw [Finset.sum_add_distrib,add_div,mean_low_bits hwidth next] at quot
  have uniform : (∑ _ : Fin (2^large), (cost:ℝ)) / (2:ℝ)^large = cost := by
    simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (ne_of_gt denom)]
  rw [uniform] at quot
  linarith

end BackreferenceMatching.Expected
end

section
namespace BackreferenceMatching.Expected

open Lax808846.Ram
open scoped BigOperators

def afterDraw (w : ℕ) (s : State) (cell n : ℕ) : State :=
  {s with pc := s.pc+1, mem := setCell w s.mem cell n}

/-- Each case describes actual physical instructions. A successful virtual
step uses at least one instruction, ensuring progress at finite horizons. -/
structure BlockSimulation (guest host : RandomProgram) (small large steps : ℕ)
    (rel : State → State → Prop) : Prop where
  width : small ≤ large
  positive : 0 < steps
  output : ∀ {u v}, rel u v → v.out=u.out
  missing : ∀ {u v}, rel u v → guest[u.pc]?=none → host[v.pc]?=none
  stop : ∀ {u v i}, rel u v → guest[u.pc]?=some (.ordinary i) → i.effect small u=none →
    ∃ k v', Prefix host large v k v' ∧ k+1 ≤ steps ∧ Terminal host large v' ∧ v'.out=u.out
  ordinary : ∀ {u v u' i}, rel u v → guest[u.pc]?=some (.ordinary i) →
    i.effect small u=some u' → ∃ k v', Prefix host large v (k+1) v' ∧ k+1 ≤ steps ∧ rel u' v'
  draw : ∀ {u v a}, rel u v → guest[u.pc]?=some (.draw a) →
    ∃ cell, host[v.pc]?=some (.draw cell) ∧ ∀ b : Fin (2^large),
      ∃ k v', Prefix host large (afterDraw large v cell b.val) k v' ∧ k+1 ≤ steps ∧
        rel (afterDraw small u a (b.val%2^small)) v'

theorem Terminal.all_draws {p : RandomProgram} {w : ℕ} {s : State} (ht : Terminal p w s) :
    ∀ b, randomStep p w s b=none := by
  obtain ⟨a,ha⟩ := ht
  intro b
  cases hf : p[s.pc]? with
  | none => simp [randomStep,hf]
  | some op =>
    cases op with
    | ordinary i => simpa [randomStep,hf] using ha
    | draw i => simp [randomStep,hf] at ha

theorem Terminal.time_le_one {p : RandomProgram} {w : ℕ} {s : State} (ht : Terminal p w s) (h : ℕ) :
    truncatedTime p w h s ≤ 1 := by
  rcases h with _|h
  · exact zero_le_one
  · obtain ⟨a,ha⟩ := ht
    cases hf : p[s.pc]? with
    | none => simp [truncatedTime,hf]
    | some op =>
      cases op with
      | ordinary i =>
        have he : i.effect w s=none := by simpa [randomStep,hf] using ha
        simp [truncatedTime,hf,he]
      | draw i => simp [randomStep,hf] at ha

/-- A bounded interpreter overhead multiplies zero-error expected time by a
constant, even for machines without a deterministic worst-case time bound. -/
theorem BlockSimulation.time {g p : RandomProgram} {gw pw B : ℕ} {R : State → State → Prop}
    (S : BlockSimulation g p gw pw B R) (h : ℕ) {u v : State} (hr : R u v) :
    truncatedTime p pw h v ≤ (B:ℝ)*truncatedTime g gw h u := by
  induction h generalizing u v with
  | zero => simp [truncatedTime]
  | succ h ih =>
    cases hf : g[u.pc]? with
    | none => simp [truncatedTime,hf,S.missing hr hf]
    | some op =>
      cases op with
      | ordinary i =>
        cases he : i.effect gw u with
        | none =>
          obtain ⟨k,v',run,hk,ht,_⟩ := S.stop hr hf he
          have ha := run.time_le (h := h+1)
          have hb := ht.time_le_one (h+1)
          have hc : (k:ℝ)+1 ≤ B := by exact_mod_cast hk
          conv_rhs => simp only [truncatedTime,hf,he,Option.elim_none,add_zero,mul_one]
          exact (ha.trans (add_le_add (le_refl (k:ℝ)) hb)).trans hc
        | some u' =>
          obtain ⟨k,v',run,hk,hr'⟩ := S.ordinary hr hf he
          have ha := run.time_step_le (h := h)
          have hb := ih hr'
          have hc : ((k+1:ℕ):ℝ) ≤ B := by exact_mod_cast hk
          conv_rhs => simp only [truncatedTime,hf,he,Option.elim_some,mul_add,mul_one]
          exact ha.trans (add_le_add hc hb)
      | draw a =>
        obtain ⟨cell,hc,hs⟩ := S.draw hr hf
        let time (v' : Fin (2^gw)) := truncatedTime g gw h (afterDraw gw u a v'.val)
        have bound := draw_block_le (cost := B-1) S.width v hc (fun b => (B:ℝ)*time b) (by
          intro b
          obtain ⟨k,v',run,hk,hr'⟩ := hs b
          exact ⟨k,v',run,by omega,ih hr'⟩)
        have cast : (1:ℝ)+((B-1:ℕ):ℝ)=B := by
          exact_mod_cast (show 1+(B-1)=B by have := S.positive; omega)
        rw [cast,←Finset.mul_sum] at bound
        conv_rhs => rw [truncatedTime,hf]
        change truncatedTime p pw (h+1) v ≤ (B:ℝ)*(1+((∑ b, time b)/(2:ℝ)^gw))
        simpa only [mul_add,mul_one,mul_div_assoc] using bound

/-- Finite reachability with the precise path length, including random choices. -/
inductive Path (p : RandomProgram) (w : ℕ) : State → ℕ → State → Prop where
  | nil (s) : Path p w s 0 s
  | cons {s t u n} (b : Fin (2^w)) (step : randomStep p w s b=some t)
      (tail : Path p w t n u) : Path p w s (n+1) u

theorem Reach.toPath {p : RandomProgram} {w : ℕ} {s v : State} (reach : Reach p w s v) :
    ∃ n, Path p w s n v := by
  induction reach with
  | nil => exact ⟨0,.nil _⟩
  | cons b st _ ih => obtain ⟨n,tail⟩ := ih; exact ⟨n+1,.cons b st tail⟩

theorem Path.of_terminal {p : RandomProgram} {w n : ℕ} {s t : State} (path : Path p w s n t)
    (ht : Terminal p w s) : t=s := by
  cases path with
  | nil => rfl
  | cons b st _ => rw [ht.all_draws b] at st; contradiction

theorem Prefix.consume {p : RandomProgram} {w k : ℕ} {s u : State} (run : Prefix p w s k u)
    {v n} (path : Path p w s n v) (stop : Terminal p w v) :
    ∃ m, n=k+m ∧ Path p w u m v := by
  induction run generalizing n with
  | nil => exact ⟨n,by omega,path⟩
  | @cons s t u i k fetch step _ ih =>
    cases path with
    | nil =>
      obtain ⟨b,hb⟩ := stop
      simp [randomStep,fetch,step] at hb
    | @cons _ t' _ j b st tail =>
      have same : t=t' := Option.some.inj (step.symm.trans (by simpa [randomStep,fetch] using st))
      subst t'
      obtain ⟨m,hlen,rest⟩ := ih tail
      exact ⟨m,by omega,rest⟩

/-- Every terminating run of the interpreter has the output of an actual
terminating run of the guest, including runs that stop on an exhausted read. -/
theorem BlockSimulation.terminal {g p : RandomProgram} {gw pw B : ℕ} {R : State → State → Prop}
    (S : BlockSimulation g p gw pw B R) {n : ℕ} {v u z : State}
    (hr : R u v) (path : Path p pw v n z) (halt : Terminal p pw z) :
    ∃ u', Reach g gw u u' ∧ Terminal g gw u' ∧ z.out=u'.out := by
  cases hf : g[u.pc]? with
  | none =>
    have hs : Terminal p pw v := ⟨0,by simp [randomStep,S.missing hr hf]⟩
    rw [path.of_terminal hs]
    exact ⟨u,.nil _,⟨0,by simp [randomStep,hf]⟩,S.output hr⟩
  | some op =>
    cases op with
    | ordinary i =>
      cases he : i.effect gw u with
      | none =>
        obtain ⟨k,v',run,_,ht,hout⟩ := S.stop hr hf he
        obtain ⟨_,_,tail⟩ := run.consume path halt
        rw [tail.of_terminal ht]
        exact ⟨u,.nil _,⟨0,by simp [randomStep,hf,he]⟩,hout⟩
      | some u' =>
        obtain ⟨k,v',run,_,hr'⟩ := S.ordinary hr hf he
        obtain ⟨m,hlen,rest⟩ := run.consume path halt
        have hlt : m < n := by omega
        obtain ⟨t,rr,ht,ho⟩ := S.terminal hr' rest halt
        exact ⟨t,.cons 0 (by simp [randomStep,hf,he]) rr,ht,ho⟩
    | draw a =>
      obtain ⟨cell,hc,hs⟩ := S.draw hr hf
      cases path with
      | nil =>
        obtain ⟨b,hb⟩ := halt
        simp [randomStep,hc] at hb
      | @cons _ v' z j b step tail =>
        have eq : afterDraw pw v cell b.val=v' := Option.some.inj (by simpa [randomStep,hc,afterDraw] using step)
        subst v'
        obtain ⟨k,y,run,_,hr'⟩ := hs b
        obtain ⟨m,hlen,rest⟩ := run.consume tail halt
        have hlt : m < j+1 := by omega
        obtain ⟨t,rr,ht,ho⟩ := S.terminal hr' rest halt
        let b' : Fin (2^gw) := ⟨b.val%2^gw,Nat.mod_lt _ (by positivity)⟩
        exact ⟨t,.cons b' (by simp [randomStep,hf,b',afterDraw]) rr,ht,ho⟩
termination_by n

/-- Apply the guest decision theorem at the entry of the translated code
and include the time charged for constructing its input on the host. -/
theorem BlockSimulation.decision {g p : RandomProgram} {gw pw B : ℕ} {R : State → State → Prop}
    (S : BlockSimulation g p gw pw B R) {x y : List ℕ} {k : ℕ} {v : State}
    (entry : Prefix p pw (initState x) k v) (hr : R (initState y) v)
    {claim : Prop} {T : ℝ} (guest : ExpectedDecision g gw y claim T) :
    ExpectedDecision p pw x claim ((k:ℝ)+(B:ℝ)*T) := by
  apply decision_after_prefix entry
  · intro z reach halt
    obtain ⟨n,path⟩ := reach.toPath
    obtain ⟨u',r,ht,hout⟩ := S.terminal hr path halt
    rw [hout]
    exact guest.1 u' (from_start.mp r) ht
  · intro h
    exact (S.time h hr).trans (mul_le_mul_of_nonneg_left (guest.2 h) (by positivity))

end BackreferenceMatching.Expected
end

section
namespace BackreferenceMatching.VirtualWord

/-- One host bitwise instruction discards exactly the bits outside the guest
word, even after the host arithmetic instruction has overflowed. -/
theorem mask_result {guest host : ℕ} (hle : guest ≤ host) (n : ℕ) :
    ((n % (2^host)) &&& (2^guest-1)) = n % (2^guest) := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hle)]

/-- A virtual memory array starting at `base` is injectively addressed within
a wide host word. Guest address constants may themselves exceed its word size. -/
def address (base guest i : ℕ) := base + i % 2^guest

theorem address_bound {base guest host : ℕ} (h : base+2^guest ≤ 2^host) (i : ℕ) :
    address base guest i < 2^host := by
  have := Nat.mod_lt i (show 0 < 2^guest by positivity)
  unfold address
  omega

theorem address_eq (base guest i j : ℕ) :
    address base guest i = address base guest j ↔ i % 2^guest = j % 2^guest := by
  simp [address]

theorem store_corresponds (mem : ℕ → ℕ) {base guest host : ℕ} (h : base+2^guest ≤ 2^host)
    (i v a : ℕ) :
    Lax808846.Ram.setCell host mem (address base guest i) (v%2^guest) (address base guest a) =
      if a%2^guest = i%2^guest then v%2^guest else mem (address base guest a) := by
  have hg : 2^guest ≤ 2^host := by omega
  have hv := (Nat.mod_lt v (show 0 < 2^guest by positivity)).trans_le hg
  simp [Lax808846.Ram.setCell,Nat.mod_eq_of_lt (address_bound h i),Nat.mod_eq_of_lt hv,address_eq]

/-- The verified IMP layout interleaves its arrays. This address formula
embeds either a contiguous virtual array or one such interleaved column. -/
def strided (base spacing guest i : ℕ) := base + spacing*(i%2^guest)

theorem strided_bound {base spacing guest host : ℕ} (hs : 0<spacing)
    (h : base+spacing*2^guest ≤ 2^host) (i : ℕ) : strided base spacing guest i < 2^host := by
  have hi := Nat.mod_lt i (show 0<2^guest by positivity)
  have hmul := Nat.mul_lt_mul_of_pos_left hi hs
  unfold strided
  omega

theorem strided_injective {spacing : ℕ} (hs : 0<spacing) (base guest i j : ℕ) :
    strided base spacing guest i = strided base spacing guest j ↔ i%2^guest=j%2^guest := by
  simp [strided,hs.ne']

theorem strided_store (mem : ℕ → ℕ) {base spacing guest host : ℕ}
    (hs : 0<spacing) (h : base+spacing*2^guest ≤ 2^host) (i v a : ℕ) :
    Lax808846.Ram.setCell host mem (strided base spacing guest i) (v%2^guest)
      (strided base spacing guest a) =
        if a%2^guest = i%2^guest then v%2^guest else mem (strided base spacing guest a) := by
  have hle : 2^guest ≤ spacing*2^guest := by simpa using Nat.mul_le_mul_right (2^guest) hs
  have hv := (Nat.mod_lt v (show 0<2^guest by positivity)).trans_le (show 2^guest ≤ 2^host by omega)
  simp [Lax808846.Ram.setCell,Nat.mod_eq_of_lt (strided_bound hs h i),Nat.mod_eq_of_lt hv,strided_injective hs]

end BackreferenceMatching.VirtualWord
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram

/-- The caller supplies disjoint bases for the initially zero guest memory and
the virtual input array. The input array is zero beyond the supplied length. -/
abbrev mask : ℕ := 0
abbrev memoryBase : ℕ := 1
abbrev inputBase : ℕ := 2
abbrev inputLen : ℕ := 3
abbrev cursor : ℕ := 4
abbrev one : ℕ := 5
abbrev addr : ℕ := 6
abbrev left : ℕ := 7
abbrev right : ℕ := 8
abbrev value : ℕ := 9
abbrev spacing : ℕ := 10

def ordinary (p : Program) : RandomProgram := p.map RandomInstr.ordinary

/-- Form the adjusted guest address. A physical literal may wrap, so mask the
address before adding the disjoint guest-memory base. -/
def locate (i : ℕ) : Program :=
  [.set addr i,.and addr addr mask,.mul addr spacing addr,.add addr addr memoryBase]

def get (i dst : ℕ) : Program := locate i ++ [.load dst addr]
def put (i src : ℕ) : Program := locate i ++ [.and value src mask,.store addr value]

def binary (op : ℕ → ℕ → ℕ → Instr) (a b c : ℕ) : Program :=
  get b left ++ get c right ++ [op value left right] ++ put a value

abbrev stride : ℕ := 20
def label (base pc : ℕ) := base + stride*pc

def fragment (base pc : ℕ) : RandomInstr → RandomProgram
  | .draw a => [RandomInstr.draw value] ++ ordinary (put a value ++ [.jump (label base (pc+1))])
  | .ordinary op =>
    let next := label base (pc+1)
    let cont (xs : Program) := ordinary (xs ++ [.jump next])
    match op with
    | .set a n => cont ([.set value n] ++ put a value)
    | .load a b => cont (get b left ++ [.mul addr spacing left,.add addr memoryBase addr,.load value addr] ++ put a value)
    | .store a b => cont (get a left ++ get b right ++ [.mul addr spacing left,.add addr memoryBase addr,.store addr right])
    | .add a b c => cont (binary .add a b c)
    | .sub a b c => cont (binary .sub a b c)
    | .mul a b c => cont (binary .mul a b c)
    | .div a b c => cont (binary .div a b c)
    | .and a b c => cont (binary .and a b c)
    | .shiftl a b c => cont (binary .shiftl a b c)
    | .not a b => cont (get b left ++ [.sub value mask left] ++ put a value)
    | .jump l => ordinary [.jump (label base l)]
    | .jzero a l => cont (get a left ++ [.jzero left (label base l)])
    | .jeof l => cont [.sub value inputLen cursor,.jzero value (label base l)]
    | .inputLength a => cont (put a inputLen)
    | .inputLoad a b => cont (get b left ++ [.mul addr spacing left,.add addr inputBase addr,.load value addr] ++ put a value)
    | .halt => ordinary [.halt]
    | .read a => cont ([.sub value inputLen cursor,.jzero value (label base pc+3),
                         .jump (label base pc+4),.halt,
                         .mul addr spacing cursor,.add addr inputBase addr,.load value addr,.add cursor cursor one] ++ put a value)
    | .write a => cont (get a left ++ [.write left])

theorem fragment_length (base pc : ℕ) (i : RandomInstr) : (fragment base pc i).length ≤ stride := by
  cases i with
  | draw a => simp [fragment,ordinary,put,locate,stride]
  | ordinary op =>
    cases op <;> simp [fragment,ordinary,get,put,locate,binary,stride]

def block (base pc : ℕ) (op : RandomInstr) : RandomProgram :=
  let code := fragment base pc op
  code ++ List.replicate (stride-code.length) (.ordinary .halt)

@[simp] theorem block_length (base pc : ℕ) (i : RandomInstr) : (block base pc i).length = stride := by
  have h := fragment_length base pc i
  simp [block]
  omega

def lowerFrom (base : ℕ) : ℕ → RandomProgram → RandomProgram
  | _,[] => []
  | pc,i::p => block base pc i ++ lowerFrom base (pc+1) p

@[simp] theorem lower_length (base pc : ℕ) (p : RandomProgram) :
    (lowerFrom base pc p).length = stride*p.length := by
  induction p generalizing pc with
  | nil => rfl
  | cons i p ih => simp [lowerFrom,ih,Nat.mul_succ,Nat.add_comm]

/-- Every instruction inside a translated fragment is fetched at its specified
physical label, independently of the length and contents of the caller. -/
theorem fetch (before : RandomProgram) (guest : RandomProgram) (pc j : ℕ) (i ins : RandomInstr)
    (hi : guest[pc]? = some i) (hj : (fragment before.length pc i)[j]? = some ins) :
    (before ++ lowerFrom before.length 0 guest)[label before.length pc+j]? = some ins := by
  have aux (base start : ℕ) (p : RandomProgram) (k : ℕ) (op : RandomInstr) (hk : p[k]? = some op)
      (hstep : (fragment base (start+k) op)[j]? = some ins) :
      (lowerFrom base start p)[stride*k+j]? = some ins := by
    induction p generalizing start k with
    | nil => simp at hk
    | cons u p ih =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hk
        subst u
        simp only [Nat.add_zero] at hstep
        have h₁ : j < (fragment base start op).length := (List.getElem?_eq_some_iff.mp hstep).choose
        have h₂ := h₁.trans_le (fragment_length base start op)
        simp only [lowerFrom,Nat.mul_zero,Nat.zero_add]
        rw [List.getElem?_append_left (by simpa using h₂)]
        unfold block
        rwa [List.getElem?_append_left h₁]
      | succ k =>
        change p[k]?=some op at hk
        have hs : start+(k+1)=(start+1)+k := by omega
        rw [hs] at hstep
        simp only [lowerFrom,Nat.mul_succ]
        rw [List.getElem?_append_right (by simp only [block_length]; omega),block_length]
        have eq : stride*k+stride+j-stride=stride*k+j := by omega
        rw [eq]
        exact ih (start+1) k hk hstep
  unfold label
  rw [List.getElem?_append_right (by omega)]
  have hs : before.length+stride*pc+j-before.length=stride*pc+j := by omega
  rw [hs]
  exact aux before.length 0 guest pc i hi (by simpa using hj)

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.Triangle.Machine

open Lax808846Proofs.Imp
open Lax808846Proofs.Compile
open Lax808846.Ram

abbrev E := Lax808846Proofs.Imp.Expr

def seqs : List Com → Com
  | [] => .skip
  | c::cs => .seq c (seqs cs)

def inc (key : String) : Com := .assign key (.add (.var key) (.lit 1))
def dec (key : String) : Com := .assign key (.sub (.var key) (.lit 1))

def widthLoop (inValue : E) : Com := seqs [
  .assign "quotient" inValue,.assign "width" (.lit 0),
  .while (.lt (.lit 0) (.var "quotient")) (seqs [
    inc "width",.assign "quotient" (.div (.var "quotient") (.lit 2))])]

def intern (key out : String) : Com := seqs [
  .ite (.eq (.get "rank" (.var key)) (.lit 0))
    (seqs [inc "rankCount",.store "rank" (.var key) (.var "rankCount")]) .skip,
  .assign out (.get "rank" (.var key))]

def pushArc (x y : String) : Com := seqs [
  inc "nodes",.store "source" (.var "nodes") (.var x),.store "dest" (.var "nodes") (.var y),
  .store "link" (.var "nodes") (.get "head" (.var x)),.store "head" (.var x) (.var "nodes")]

def loadEdge : Com := seqs [
  .read "u",.read "v",intern "u" "a",intern "v" "b",pushArc "a" "b",pushArc "b" "a",dec "edges"]

def emit (v : E) : Com := seqs [.store "buffer" (.var "len") v,inc "len"]

def field (v : E) : Com := seqs [
  .assign "bits" v,.assign "remaining" (.var "width"),
  .while (.lt (.lit 0) (.var "remaining")) (seqs [
    emit (.and (.var "bits") (.lit 1)),.assign "bits" (.div (.var "bits") (.lit 2)),dec "remaining"]),
  emit (.lit 2)]

def row : Com := seqs [
  .assign "ptr" (.get "head" (.var "row")),
  .while (.lt (.lit 0) (.var "ptr")) (seqs [
    field (.get "dest" (.var "ptr")),.assign "ptr" (.get "link" (.var "ptr"))]),
  emit (.lit 3),inc "row"]

def edgeRow : Com := seqs [
  field (.get "source" (.var "arc")),field (.get "dest" (.var "arc")),emit (.lit 3),inc "arc"]

/-- Build the complete read-only input of the fixed matching machine. The
only visit to an original vertex number is a direct-address rank lookup. -/
def prepare (guestConstant : ℕ) : Com := seqs [
  .read "vertices",.read "edges",.while (.lt (.lit 0) (.var "edges")) loadEdge,
  widthLoop (.add (.var "nodes") (.lit 2)),
  .while (.lt (.var "row") (.add (.var "nodes") (.lit 1))) row,emit (.lit 4),
  .assign "arc" (.lit 1),.while (.lt (.var "arc") (.add (.var "nodes") (.lit 1))) edgeRow,
  widthLoop (.add (.var "len") (.lit 15)),
  .assign "wordMask" (.sub (.shiftl (.lit 1) (.mul (.lit (guestConstant+1)) (.var "width"))) (.lit 1))]

def layout : Layout where
  scalars := ["vertices","edges","u","v","a","b","nodes","rankCount","width","quotient","remaining",
    "bits","ptr","row","arc","len","wordMask"]
  arrays := ["rank","source","dest","link","head","buffer","guest"]
  temps := 12

theorem layout_ok (c : ℕ) : Lax808846Proofs.Compile.Com.Ok layout (prepare c) := by
  simp [layout,prepare,seqs,widthLoop,loadEdge,intern,pushArc,field,emit,row,edgeRow,inc,dec,
    Lax808846Proofs.Compile.Com.Ok,Lax808846Proofs.Compile.Cond.Ok,Lax808846Proofs.Compile.condExpr,
    Lax808846Proofs.Compile.Expr.Ok]

/-- Copy the computed input length and word mask into the interpreter's
reserved registers. The two named array bases are absolute physical addresses. -/
def setup : Lax808846.Ram.Program := [
  .set VirtualProgram.cursor 0,
  .add VirtualProgram.mask (layout.varAddr "wordMask") VirtualProgram.cursor,
  .add VirtualProgram.inputLen (layout.varAddr "len") VirtualProgram.cursor,
  .set VirtualProgram.memoryBase (layout.arrBase "guest"),
  .set VirtualProgram.inputBase (layout.arrBase "buffer"),
  .set VirtualProgram.one 1,
  .set VirtualProgram.spacing layout.arrays.length]

def preparationCode (a : ℕ) : RandomProgram := VirtualProgram.ordinary (compile layout (prepare a) 0 ++ setup)

def program (guest : RandomProgram) (a : ℕ) : RandomProgram :=
  preparationCode a ++ VirtualProgram.lowerFrom (preparationCode a).length 0 guest

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram

/-- The two arrays are disjoint columns of the host layout. The low eleven
cells are the interpreter registers. Bounds apply to every guest address. -/
structure MemoryLayout (small large : ℕ) where
  ramBase : ℕ
  romBase : ℕ
  pitch : ℕ
  pitch_pos : 0 < pitch
  ram_low : 11 ≤ ramBase
  rom_low : 11 ≤ romBase
  ram_end : ramBase+pitch*2^small ≤ 2^large
  rom_end : romBase+pitch*2^small ≤ 2^large
  separate : ∀ i j, VirtualWord.strided ramBase pitch small i ≠ VirtualWord.strided romBase pitch small j

namespace MemoryLayout

variable {g h : ℕ}

def ram (L : MemoryLayout g h) (i : ℕ) := VirtualWord.strided L.ramBase L.pitch g i
def rom (L : MemoryLayout g h) (i : ℕ) := VirtualWord.strided L.romBase L.pitch g i

theorem ram_fits (L : MemoryLayout g h) (i : ℕ) : L.ram i < 2^h :=
  VirtualWord.strided_bound L.pitch_pos L.ram_end i

theorem rom_fits (L : MemoryLayout g h) (i : ℕ) : L.rom i < 2^h :=
  VirtualWord.strided_bound L.pitch_pos L.rom_end i

theorem ram_registers (L : MemoryLayout g h) (i : ℕ) : 11 ≤ L.ram i :=
  L.ram_low.trans (Nat.le_add_right ..)

theorem rom_registers (L : MemoryLayout g h) (i : ℕ) : 11 ≤ L.rom i :=
  L.rom_low.trans (Nat.le_add_right ..)

theorem registers_fit (L : MemoryLayout g h) : 11 < 2^h := (L.ram_registers 0).trans_lt (L.ram_fits 0)

theorem widths (L : MemoryLayout g h) : g ≤ h := by
  have hp : 2^g ≤ L.pitch*2^g := by simpa using Nat.mul_le_mul_right (2^g) L.pitch_pos
  have hend := L.ram_end
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

def fixed (r : ℕ) : Prop := r<6 ∨ r=spacing

def controls (L : MemoryLayout g h) (len pos : ℕ) : ℕ → ℕ
  | 0 => 2^g-1
  | 1 => L.ramBase
  | 2 => L.romBase
  | 3 => len
  | 4 => pos
  | 5 => 1
  | 10 => L.pitch
  | _ => 0

/-- The data-memory invariant is extensional over all guest addresses. An
input cell beyond the virtual input tape can be represented by a zero here. -/
structure Frame (L : MemoryLayout g h) (len pos : ℕ) (physical data input : ℕ → ℕ) : Prop where
  control : ∀ r, fixed r → physical r=L.controls len pos r
  memory : ∀ i, physical (L.ram i)=data (i%2^g)
  tape : ∀ i, physical (L.rom i)=input (i%2^g)%2^g
  bounded : ∀ i, data (i%2^g)<2^g

theorem Frame.scratch {L : MemoryLayout g h} {len pos r val : ℕ} {mem data input : ℕ → ℕ}
    (fr : Frame L len pos mem data input) (lo : 6 ≤ r) (hi : r ≤ 9) :
    Frame L len pos (setCell h mem r val) data input := by
  have cap := L.registers_fit
  have red : r%2^h=r := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro j hj
    have diff : j≠r := by unfold fixed spacing at hj; omega
    simpa [setCell,red,diff] using fr.control j hj
  · intro i
    have diff : L.ram i≠r := by have := L.ram_registers i; omega
    simpa [setCell,red,diff] using fr.memory i
  · intro i
    have diff : L.rom i≠r := by have := L.rom_registers i; omega
    simpa [setCell,red,diff] using fr.tape i
  · exact fr.bounded

theorem Frame.store {L : MemoryLayout g h} {len pos : ℕ} {mem data input : ℕ → ℕ}
    (fr : Frame L len pos mem data input) (addr val : ℕ) :
    Frame L len pos (setCell h mem (L.ram addr) (val%2^g)) (setCell g data addr val) input := by
  have red := Nat.mod_eq_of_lt (L.ram_fits addr)
  constructor
  · intro j hj
    have diff : j≠L.ram addr := by have := L.ram_registers addr; unfold fixed spacing at hj; omega
    simpa [setCell,red,diff] using fr.control j hj
  · intro i
    rw [ram,ram,VirtualWord.strided_store _ L.pitch_pos L.ram_end]
    simp only [setCell]
    split
    · rfl
    · exact fr.memory i
  · intro i
    have diff : L.rom i≠L.ram addr := Ne.symm (L.separate addr i)
    simpa [setCell,red,diff] using fr.tape i
  · intro i
    unfold setCell
    split
    · exact Nat.mod_lt _ (by positivity)
    · exact fr.bounded i

theorem Frame.move_cursor {L : MemoryLayout g h} {len pos next : ℕ} {mem data input : ℕ → ℕ}
    (fr : Frame L len pos mem data input) (bound : next < 2^h) :
    Frame L len next (setCell h mem cursor next) data input := by
  have cap := L.registers_fit
  have red : cursor%2^h=cursor := Nat.mod_eq_of_lt (by unfold cursor; omega)
  constructor
  · intro j hj
    have ranges : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=10 := by unfold fixed spacing at hj; omega
    have orig := fr.control j hj
    rcases ranges with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [setCell,red,cursor,Nat.mod_eq_of_lt bound,controls] at orig ⊢ <;> assumption
  · intro i
    have diff : L.ram i≠cursor := by have := L.ram_registers i; unfold cursor; omega
    simpa [setCell,red,diff] using fr.memory i
  · intro i
    have diff : L.rom i≠cursor := by have := L.rom_registers i; unfold cursor; omega
    simpa [setCell,red,diff] using fr.tape i
  · exact fr.bounded

end MemoryLayout
end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets

theorem double_log (m : ℕ) : logFactor (2*m) ≤ logFactor m+1 := by
  have a := scale_fits m
  have z : 2*m+2 < 2^(logFactor m+1) := by rw [pow_succ]; omega
  have b := (Nat.log2_lt (n := 2*m+2) (by omega)).mpr z
  unfold logFactor at b ⊢
  omega

theorem text_linear_log (g : InputGraph) :
    (rankedWord g).length+2 ≤ 22*(g.edges.length+2)*logFactor g.edges.length := by
  let m := g.edges.length
  have h := double_log m
  have logPos : 1 ≤ logFactor m := by unfold logFactor; omega
  rw [ranked_length]
  change 6*m*(logFactor (2*m)+1)+4*m+2+2 ≤ _
  have lm := Nat.mul_le_mul_left (6*m) (show logFactor (2*m)+1 ≤ logFactor m+2 by omega)
  have mm := Nat.mul_le_mul_left m logPos
  change _ ≤ 22*(m+2)*logFactor m
  nlinarith

private theorem text_polynomial (g : InputGraph) :
    (rankedWord g).length+15 ≤ 40*(g.vertices+10)^4 := by
  let m := g.edges.length
  have lg : logFactor (2*m) ≤ 2*m+3 := by
    unfold logFactor
    have := Nat.log2_le_self (2*m+2)
    omega
  have edge := edge_bound g
  have em : m+2 ≤ (g.vertices+10)^2 := (Nat.add_le_add_right edge 2).trans (by ring_nf; omega)
  have sq := Nat.pow_le_pow_left em 2
  rw [←pow_mul] at sq
  have len : (rankedWord g).length+15 ≤ 40*(m+2)^2 := by
    rw [ranked_length]
    change 6*m*(logFactor (2*m)+1)+4*m+2+15 ≤ _
    nlinarith [Nat.mul_le_mul_left (6*m) lg]
  exact len.trans (Nat.mul_le_mul_left 40 sq)

def workBound (a : ℕ) (g : InputGraph) :=
  2^(wordBits a ((rankedWord g).length+13)) + g.vertices+(rankedWord g).length+2*g.edges.length+a+40

theorem work_polynomial (a : ℕ) : ∃ C d : ℕ, ∀ g : InputGraph,
    workBound a g ≤ C*(g.vertices+10)^d := by
  refine ⟨80^(a+1)+a+100,4*(a+1),?_⟩
  intro g
  let N := g.vertices+10
  let K := N^(4*(a+1))
  have positive : 1 ≤ N := by dsimp [N]; omega
  have kp : 1 ≤ K := Nat.one_le_pow _ _ positive
  have h4 : N^4 ≤ K := Nat.pow_le_pow_right positive (by omega)
  have h2 : N^2 ≤ K := Nat.pow_le_pow_right positive (by omega)
  have h1 : N ≤ K := by simpa using (Nat.pow_le_pow_right (n := N) positive (show 1 ≤ 4*(a+1) by omega))
  have len := text_polynomial g
  change (rankedWord g).length+15 ≤ 40*N^4 at len
  have cap := word_capacity_le a ((rankedWord g).length+13)
  have poly : 2*((rankedWord g).length+13+2) ≤ 80*N^4 := by omega
  have big := cap.trans (Nat.pow_le_pow_left poly (a+1))
  rw [mul_pow,←pow_mul] at big
  change 2^(wordBits a ((rankedWord g).length+13)) ≤ 80^(a+1)*K at big
  have m : g.edges.length ≤ K := (edge_bound g).trans ((Nat.pow_le_pow_left (show g.vertices ≤ N by dsimp [N]; omega) 2).trans h2)
  have v : g.vertices ≤ K := (show g.vertices ≤ N by dsimp [N]; omega).trans h1
  unfold workBound
  change _ ≤ (80^(a+1)+a+100)*K
  nlinarith [Nat.mul_le_mul_left a kp]

theorem host_fits (a : ℕ) : ∃ W : ℕ, ∀ g : InputGraph,
    layout.FitsWords (workBound a g) (wordBits W (g.vertices+8)) := by
  obtain ⟨C,d,poly⟩ := work_polynomial a
  obtain ⟨W,fit⟩ := polynomial_layout_fits layout C d
  exact ⟨W,fun g => fit (g.vertices+8) (workBound a g) ((show 1 < 40 by decide).trans_le (Nat.le_add_left 40 _)) (poly g)⟩

end BackreferenceMatching.Triangle.Machine
end

section
-- Source: lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.
-- Apache-2.0; the import paths select this project's copy of the same machine.

/-!
Reasoning kit for the word machine: the equations of the concept's
definitions, composition of runs, the placement predicate `Fits`, and
the three bitwise identities the compiler's lowered operators need.

The raw defining equations are proved by `rfl`. The concept's `step` and
`Instr.effect` are defined by pattern matching, and `simp`-unfolding
such a definition creates an auxiliary declaration named after it — in
the concept's namespace, which this package is not allowed to declare
into. So the equations are restated here, in this package's namespace,
and only these are ever used.

The word length appears in two places: every value the machine produces
carries a `% 2 ^ w`, and every data-memory address or input index
carries one. Program addresses are untruncated. The lemmas
below come in two flavours accordingly — the raw equation, with the
`_eq` suffix, and the version whose hypothesis is that the addresses are
words, in which case `Nat.mod_eq_of_lt` removes the reduction.
Everything above this file uses only the second flavour, which is what
makes the simulation an equality with the unbounded reference semantics
rather than a congruence modulo `2 ^ w`. The value a machine
instruction writes keeps its `% 2 ^ w`, because that reduction lives
inside `setCell` and is removed at the point where the value is read
back out, by `setCell_self`.

The bitwise identities are here because they are facts about `Nat`, not
about the machine, and because they are what makes the instruction set
of the concept a generating set: `∨`, `⊕` and `≫` are not instructions,
and the compiler emits the three-and-four instruction blocks the
concept's notes tabulate. Each is `#guard`ed on small cases before it is
proved.
-/

namespace Lax808846Proofs.Machine

open Lax808846.Ram

/-- There is at least one word. -/
theorem two_pow_pos (w : ℕ) : 0 < 2 ^ w := by positivity

/-! ### Memory -/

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

/-! ### Instructions

An instruction that writes memory uses one `setCell`. Control and
output instructions preserve memory, and every instruction preserves
the original input array. -/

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

/-! ### Running -/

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

/-! ### Bitwise identities

The three operations of the reference language that are not
instructions — disjunction, exclusive or, and the right shift — are
compiled to the blocks the concept's notes tabulate, and these are the
three facts that make those blocks compute what they claim to. None of
them is in mathlib in this form. Each is falsifiable on small numbers,
so each is `#guard`ed on small numbers before it is proved. -/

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

/-! The compiler works with `Nat.land`, `Nat.lor` and `Nat.xor`, which
is what the concept's `Instr.effect` and the reference language's
`Bop.apply` are written with, so the identities are stated in that form;
the bit-level proofs above are in the notation `Nat.testBit`'s simp set
speaks. -/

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

/-! ### Placement -/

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
-- Source: lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.
-- Apache-2.0; the import paths select this project's copy of the same machine.

/-!
The simulation theorem: a terminating IMP+ run whose values all stay
below `B` is matched, at every word length `w` with `B ≤ 2 ^ w`, by a
run of the compiled machine program, in a number of steps bounded by a
constant of the layout times the cost of the IMP+ run.

The word length is dealt with in one line of mathematics, repeated at
every instruction: `Nat.mod_eq_of_lt`. Under the bound, every value the
machine produces is already a word, so every `% 2 ^ w` of the concept's
semantics is the identity and the word machine tracks the unbounded
reference semantics of IMP+ exactly — not up to congruence modulo
`2 ^ w`, but on the nose. The one place where a value is *not* a word is
the shifted power of two of the lowered right shift, and there the
truncation is what makes the block right: `2 ^ n % 2 ^ w` is zero for a
shift distance of `w` or more, and division by zero is zero, which is
what the shift of a word by that distance is anyway.

The boundedness invariant is threaded through the simulation induction
rather than routed through an auxiliary unbounded machine: there is
exactly one place per instruction where the bound is needed, the
hypotheses that supply it (`Layout.FitsWords` and the bounded
derivation) are already in scope there, and an intermediate machine
would have to be defined, given its own simulation, and then bridged —
three artefacts where the invariant costs one hypothesis.

The invariant is `Represents`: each scalar sits in its cell, each array
entry *within its declared length* sits in its cell, and the tapes
agree. Array lengths never reach the machine — they only decide which
IMP+ programs have a derivation — so the all-zero memory of a starting
machine represents an environment whose arrays are zero-filled, of
whatever lengths.

Straight-line code is described by `Reaches`, which bundles what every
such block guarantees: it gets to the instruction just past itself, in
at most as many steps as it has instructions, with the tapes untouched,
and touching only the temporaries from `d` upwards. That last clause is
the frame condition, and it is why the compiler can compile the operands
of a binary operator at consecutive depths and rely on the first result
surviving the second computation. What a block *computes* is not part of
`Reaches`: on this machine a value lives in a cell, so the value a block
leaves is stated separately, as `s'.mem d = v`, and the frame condition
is what carries it forward.
-/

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

/-! ### Word-length housekeeping

Three inequalities are needed at almost every instruction: the two
extra temporary cells are addressable, and so is cell `1`, which the
compiled assignment uses for the address it stores through. -/

theorem one_lt_two_pow {L : Layout} {B w : ℕ} (h : L.FitsWords B w) : 1 < 2 ^ w :=
  lt_of_le_of_lt (Nat.le_add_left 1 L.temps) (L.temps_add_one_lt_two_pow h)

theorem lt_two_pow_of_le_temps {L : Layout} {B w d : ℕ} (h : L.FitsWords B w)
    (hd : d ≤ L.temps + 1) : d < 2 ^ w :=
  lt_of_le_of_lt hd (L.temps_add_one_lt_two_pow h)

/-! ### The block of a binary operator

Six of the nine operators are one instruction; the three that are not
are the blocks of the concept's notes, and this is where the identities
of `Machine.lean` are cashed. Every step writes a temporary, so every
step is one `reaches_write`. -/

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

/-! ### Address arithmetic

`Layout.idxCode` is the only place where the interleaved layout is
computed with: the index in cell `d` becomes the address of that entry
of `a`, in the same cell, through one multiplication and one addition.
Every intermediate is below the address it builds, which the layout's
span keeps a word. -/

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

/-! ### Expressions -/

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

/-! ### The constant

Every construct of IMP+ costs at least one, and compiles to at most a
fixed number of instructions per unit of that cost. The fixed number
depends neither on the layout nor on the program, the input or the word
length. Nothing here is tight. -/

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

/-! ### Jumps -/

theorem run_jump {w : ℕ} {p : Program} {s : State} {l : ℕ}
    (h : p[s.pc]? = some (Instr.jump l)) :
    run w p 1 s = some { s with pc := l } := by rw [run_one h]; rfl

theorem run_jzero {w : ℕ} {p : Program} {s : State} {a l : ℕ} (ha : a < 2 ^ w)
    (h : p[s.pc]? = some (Instr.jzero a l)) :
    run w p 1 s = some { s with pc := if s.mem a = 0 then l else s.pc + 1 } := by
  rw [run_one h, effect_jzero ha]

/-! ### The simulation theorem -/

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

/-! ### From an IMP+ derivation to a machine run

The two ends are joined here: the all-zero memory of a starting machine
represents the initial environment for *any* declared array lengths,
and the halt instruction after the code is what stops the machine. -/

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

/-- **The simulation theorem.** Let an IMP+ program `c` run on input
`x` to a final environment at cost `k`, with every value it produces
below `B`, and let `w` be a word length at which the layout and the
bound fit — `B ≤ 2 ^ w` and `L.span B ≤ 2 ^ w`. Then the compiled
machine program, at word length `w`, runs on the same input, halts with
the same output, and executes at most `L.const * k + 1` instructions (including the final `halt`). The
constant depends on the layout alone: not on the program, not on the
input, and not on the word length. The array lengths `ext` are the
user's free choice and cost nothing. -/
theorem compileProgram_runsTo {L : Layout} {B w : ℕ} {c : Com} {ext : String → ℕ}
    {x : List ℕ} {σ' : Env} {k : ℕ} (hfit : L.FitsWords B w) (hok : Com.Ok L c)
    (hx : ∀ v ∈ x, v < B) (hbs : BigStepB B c (initEnv ext x) σ' k) :
    ∃ t ≤ L.const * k + 1, RunsTo w (compileProgram L c) x σ'.out t := by
  obtain ⟨t, s', ht, hr, hpc, hrep⟩ :=
    compile_correct hfit hbs hok (initEnv_inpBounded ext hx) 0 (initState x) rfl
      (represents_initState L ext x) (fits_self _ _)
  have hhalt : (compileProgram L c)[s'.pc]? = some Instr.halt := by
    rw [hpc, compileProgram]
    rw [List.getElem?_append_right (by simp)]
    simp
  refine ⟨t + 1, Nat.add_le_add_right ht 1, t, s', hr, ?_, ?_, ?_⟩
  · rw [step_eq, hhalt]; rfl
  · rw [← hrep.out]
  · rw [terminalCost_of_getElem? hhalt]

/-! ### A sanity check

The interface is exercised once, on the smallest program that writes
anything, so that the hypotheses of the simulation theorem are known to
be dischargeable and its conclusion is known to be a statement about
the machine of the concept. Programs are the business of the layers
above this one. -/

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

section
-- Source: lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7.
-- Apache-2.0; the import paths select this project's copy of the same machine.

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

/-- The `hdef` obligation of the loop rule for an equality test, with
the truth value characterized: the caller supplies the two operands and
gets back both that the condition evaluates and what its value means. -/
theorem evalB_condEq_isSome {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    ∃ v, (Cond.eq e f).evalB B σ = some v ∧ (v = true ↔ m = n) :=
  ⟨_, evalB_condEq he hf, by simp⟩

/-- The `hdef` obligation of the loop rule for an order test, with the
truth value characterized. -/
theorem evalB_condLt_isSome {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    ∃ v, (Cond.lt e f).evalB B σ = some v ∧ (v = true ↔ m < n) :=
  ⟨_, evalB_condLt he hf, by simp⟩

/-- The `hdef` obligation for the commonest loop condition of all, two
scalars compared: nothing is asked but that both are below the bound. -/
theorem evalB_condLt_vars {B : ℕ} {x y : String} {σ : Env}
    (hx : σ.vars x < B) (hy : σ.vars y < B) :
    ∃ v, (Cond.lt (.var x) (.var y)).evalB B σ = some v :=
  ⟨_, evalB_condLt (evalB_var hx) (evalB_var hy)⟩

/-- The `hdef` obligation for a scalar compared against a literal. -/
theorem evalB_condLt_var_lit {B : ℕ} {x : String} {n : ℕ} {σ : Env}
    (hx : σ.vars x < B) (hn : n < B) :
    ∃ v, (Cond.lt (.var x) (.lit n)).evalB B σ = some v :=
  ⟨_, evalB_condLt (evalB_var hx) (evalB_lit hn)⟩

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

/-- `Run B c σ σ' K`: started in `σ`, the command `c` terminates in `σ'`
at a cost of at most `K`, every value it produces staying below `B`.
This is the judgment every algorithm proof is written in; the cost is a
bound rather than a value, so the arithmetic of the cost model never has
to be matched syntactically. -/
def Run (B : ℕ) (c : Com) (σ σ' : Env) (K : ℕ) : Prop := ∃ k ≤ K, BigStepB B c σ σ' k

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

/-- The final environment matters only up to equality, and rules
produce it in whatever shape the update chain has. -/
theorem Run.congr {B : ℕ} {c : Com} {σ σ' σ'' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hσ : σ' = σ'') : Run B c σ σ'' K := hσ ▸ h

/-- A run consumes the input tape, so a bound on it is preserved. -/
theorem Run.inpBounded {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hσ : σ.InpBounded B) : σ'.InpBounded B := by
  obtain ⟨_, _, hbs⟩ := h; exact hbs.inpBounded hσ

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

/-- **The counted while rule**, the common case: an invariant, a
variant that strictly decreases, and one bound `P` on the cost of an
iteration. -/
theorem Run.while_count {B : ℕ} {b : Cond} {c : Com} (I : Env → Prop) (V : Env → ℕ) (P : ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true → ∃ σ', Run B c σ σ' P ∧ I σ' ∧ V σ' < V σ)
    {σ : Env} (hI : I σ) :
    ∃ σ', Run B (.while b c) σ σ' ((1 + b.size + P) * V σ + 1 + b.size) ∧ I σ' ∧
      b.evalB B σ' = some false := by
  have key : ∀ τ, I τ → b.evalB B τ = some true →
      ∃ τ' K, Run B c τ τ' K ∧ I τ' ∧
        1 + b.size + K + (1 + b.size + P) * V τ' ≤ (1 + b.size + P) * V τ := by
    intro τ hIτ hv
    obtain ⟨τ', hrun, hI', hV⟩ := hstep τ hIτ hv
    refine ⟨τ', P, hrun, hI', ?_⟩
    calc 1 + b.size + P + (1 + b.size + P) * V τ'
        = (1 + b.size + P) * (V τ' + 1) := by ring
      _ ≤ (1 + b.size + P) * V τ := Nat.mul_le_mul_left _ hV
  obtain ⟨σ', K, hrun, hI', hfalse, hpay⟩ :=
    Run.while_potential I (fun σ => (1 + b.size + P) * V σ) hdef key hI
  exact ⟨σ', hrun.mono (by omega), hI', hfalse⟩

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
end

section
namespace BackreferenceMatching.OutputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def Emits (B : ℕ) (c : Com) (σ : Env) (out : List ℕ) (K : ℕ) : Prop :=
  Lax808846Proofs.Reasoning.Run B c σ {σ with out := σ.out ++ out} K

theorem emits_write {B val : ℕ} {e : Lax808846Proofs.Imp.Expr} {σ : Env} (h : e.evalB B σ = some val) :
    Emits B (.write e) σ [val] (1+e.size) := Lax808846Proofs.Reasoning.Run.write h

theorem emits_seq {B K J : ℕ} {c d : Com} {σ : Env} {u v : List ℕ}
    (h : Emits B c σ u K) (h' : Emits B d {σ with out := σ.out ++ u} v J) :
    Emits B (.seq c d) σ (u ++ v) (K+J) := by
  simpa [Emits,List.append_assoc] using Lax808846Proofs.Reasoning.Run.seq h h'

theorem emits_skip (B : ℕ) (σ : Env) : Emits B .skip σ [] 1 := by
  simpa [Emits] using Lax808846Proofs.Reasoning.Run.skip (σ := σ) (B := B)

def prints : List Lax808846Proofs.Imp.Expr → Com
  | [] => .skip
  | e :: es => .seq (.write e) (prints es)

def printsCost (es : List Lax808846Proofs.Imp.Expr) : ℕ := (es.map fun e => 1+e.size).sum+1

theorem prints_spec {B : ℕ} (σ : Env) (es : List Lax808846Proofs.Imp.Expr) (vs : List ℕ)
    (h : es.Forall₂ (fun e v => e.evalB B σ = some v) vs) :
    Emits B (prints es) σ vs (printsCost es) := by
  induction es generalizing σ vs with
  | nil => cases h; exact emits_skip B σ
  | cons e es ih =>
    cases h with
    | cons he hs =>
      rename_i v vs
      have hout (e' : Lax808846Proofs.Imp.Expr) : e'.evalB B {σ with out := σ.out ++ [v]} = e'.evalB B σ := by
        induction e' with
        | lit => rfl
        | var => rfl
        | get _ _ hi => simp [Lax808846Proofs.Imp.Expr.evalB,hi]
        | bin _ _ _ h₁ h₂ => simp [Lax808846Proofs.Imp.Expr.evalB,h₁,h₂]
      have htail := ih {σ with out := σ.out ++ [v]} vs
        (hs.imp (fun e' v' he' => by rw [hout]; exact he'))
      simpa [prints,printsCost,Nat.add_assoc] using emits_seq (emits_write he) htail

theorem while_step {B : ℕ} {c : Com} {b : Cond} {σ τ η : Env} {I J : ℕ}
    (hb : b.evalB B σ = some true) (hc : Lax808846Proofs.Reasoning.Run B c σ τ I) (hr : Lax808846Proofs.Reasoning.Run B (.while b c) τ η J) :
    Lax808846Proofs.Reasoning.Run B (.while b c) σ η (1+b.size+I+J) := by
  obtain ⟨i,hi,he⟩ := hc
  obtain ⟨j,hj,hr⟩ := hr
  exact ⟨_,by omega,.while_true hb he hr⟩

def loopAt (σ : Env) (x : String) (i : ℕ) (out : List ℕ) : Env :=
  {σ.setVar x i with out := out}

@[simp] theorem loopAt_counter (σ : Env) (x : String) (i : ℕ) (out : List ℕ) :
    (loopAt σ x i out).vars x = i := by simp [loopAt,Env.setVar]

@[simp] theorem loopAt_other (σ : Env) {x y : String} (hy : y ≠ x) (i : ℕ) (out : List ℕ) :
    (loopAt σ x i out).vars y = σ.vars y := by simp [loopAt,Env.setVar,hy]

private theorem loopAt_twice (σ : Env) (x : String) (i j : ℕ) (o : List ℕ) :
    (loopAt σ x i o).setVar x j = loopAt σ x j o := by
  simp [loopAt,Env.setVar]
  funext y
  by_cases h : y = x <;> simp [h]

private theorem loopAt_restore (σ : Env) (x : String) (h : σ.vars x = 0) (o : List ℕ) :
    loopAt σ x 0 o = {σ with out := o} := by
  have he : (fun y => if y=x then 0 else σ.vars y) = σ.vars := by
    funext y
    by_cases hy : y = x <;> simp [hy,h]
  simp [loopAt,Env.setVar,he]

def forWrites (x : String) (stop : Lax808846Proofs.Imp.Expr) (body : Com) : Com :=
  .seq (.while (.lt (.var x) stop) (.seq body (.assign x (.add (.var x) (.lit 1)))))
    (.assign x (.lit 0))

/-- A counted loop emits the concatenation of its iterations. Its index is
restored to zero, so a later loop may reuse the same scalar. -/
theorem forWrites_spec {B n P : ℕ} {σ : Env} {x : String} {stop : Lax808846Proofs.Imp.Expr} {body : Com}
    {f : ℕ → List ℕ} (hB : 1 < B) (hn : n < B) (h0 : σ.vars x = 0)
    (hstop : ∀ i ≤ n, ∀ o, stop.evalB B (loopAt σ x i o) = some n)
    (hbody : ∀ i < n, ∀ o, Emits B body (loopAt σ x i o) (f i) P) :
    Emits B (forWrites x stop body) σ ((List.range n).flatMap f)
      ((P+stop.size+7)*n + stop.size+5) := by
  let cond := Cond.lt (.var x) stop
  let step := Com.seq body (.assign x (.add (.var x) (.lit 1)))
  have test (i : ℕ) (hi : i ≤ n) (o : List ℕ) :
      cond.evalB B (loopAt σ x i o) = some (decide (i < n)) :=
    by
      have ev := evalB_var (σ := loopAt σ x i o) (x := x)
        (show (loopAt σ x i o).vars x < B by simpa using hi.trans_lt hn)
      simpa only [loopAt_counter] using evalB_condLt ev (hstop i hi o)

  have iter (r i : ℕ) (hs : i+r=n) (o : List ℕ) :
      Lax808846Proofs.Reasoning.Run B (.while cond step) (loopAt σ x i o)
        (loopAt σ x n (o ++ (List.range' i r).flatMap f))
        ((P+stop.size+7)*r + stop.size+3) := by
    induction r generalizing i o with
    | zero =>
      have hi : i = n := by omega
      subst i
      have hf : cond.evalB B (loopAt σ x n o) = some false := by simpa using test n (by omega) o
      have he := Lax808846Proofs.Reasoning.Run.while_false (c := step) hf
      convert he using 1 <;> simp [cond] <;> ring
    | succ r ih =>
      have hi : i < n := by omega
      have hc : cond.evalB B (loopAt σ x i o) = some true := by simpa [hi] using test i hi.le o
      let o' := o ++ f i
      have hwrite : Lax808846Proofs.Reasoning.Run B body (loopAt σ x i o) (loopAt σ x i o') P := hbody i hi o
      have hinc : (Lax808846Proofs.Imp.Expr.add (.var x) (.lit 1)).evalB B (loopAt σ x i o') = some (i+1) := by
        apply evalB_bin (m := i) (n := 1)
        · simpa only [loopAt_counter] using evalB_var (σ := loopAt σ x i o') (x := x)
            (show (loopAt σ x i o').vars x < B by simpa using hi.trans hn)
        · exact evalB_lit hB
        · simpa using (show i+1 < B by omega)
      have hass := Lax808846Proofs.Reasoning.Run.assign (x := x) hinc
      rw [loopAt_twice] at hass
      have he := while_step hc (Lax808846Proofs.Reasoning.Run.seq hwrite hass) (ih (i+1) (by omega) o')
      convert he using 1 <;> simp [step,cond,o',List.range'_succ,List.append_assoc,Nat.mul_succ] <;> ring
  have hrun := iter n 0 (by omega) σ.out
  rw [loopAt_restore σ x h0] at hrun
  let out := σ.out ++ (List.range' 0 n).flatMap f
  have hreset := Lax808846Proofs.Reasoning.Run.assign (σ := loopAt σ x n out) (x := x) (evalB_lit (show 0 < B by omega))
  rw [loopAt_twice,loopAt_restore σ x h0] at hreset
  simpa [Emits,forWrites,cond,step,out,List.range_eq_range',Nat.add_assoc] using Lax808846Proofs.Reasoning.Run.seq hrun hreset

end BackreferenceMatching.OutputRAM
end

section
namespace BackreferenceMatching.Triangle.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The remaining cells of the preallocated input buffer are ordinary zeroes. -/
def Buffer (capacity : ℕ) (xs : List ℕ) (s : Env) : Prop :=
  s.vars "len"=xs.length ∧ xs.length ≤ capacity ∧
    s.arrs "buffer"=xs++List.replicate (capacity-xs.length) 0

def appendCell (s : Env) (v : ℕ) :=
  (s.setArr "buffer" (s.vars "len") v).setVar "len" (s.vars "len"+1)

theorem Buffer.push {capacity : ℕ} {xs : List ℕ} {s : Env} (buf : Buffer capacity xs s)
    (v : ℕ) (room : xs.length < capacity) : Buffer capacity (xs++[v]) (appendCell s v) := by
  obtain ⟨hlen,hcap,hwords⟩ := buf
  refine ⟨by simp [appendCell,Env.setVar,hlen],by simp; omega,?_⟩
  have rem : capacity-xs.length=(capacity-(xs.length+1))+1 := by omega
  simp only [appendCell,Env.setVar,Env.setArr,if_pos rfl,hlen,hwords,List.length_append,List.length_singleton]
  rw [List.set_append_right _ _ (le_refl _),Nat.sub_self,rem,List.replicate_succ,List.set_cons_zero]
  simp [List.append_assoc]

theorem emit_run (B capacity : ℕ) (s : Env) (xs : List ℕ) (arg : E) (v : ℕ)
    (buf : Buffer capacity xs s) (room : xs.length < capacity) (bound : xs.length+1 < B)
    (value : arg.evalB B s=some v) :
    Lax808846Proofs.Reasoning.Run B (emit arg) s (appendCell s v) (arg.size+7) := by
  let t := s.setArr "buffer" (s.vars "len") v
  have nlen := buf.1
  have read : (Lax808846Proofs.Imp.Expr.var "len").evalB B s=some (s.vars "len") :=
    evalB_var (by omega : s.vars "len" < B)
  have store := Lax808846Proofs.Reasoning.Run.store (a := "buffer") read value (by
    rw [buf.2.2,nlen,List.length_append,List.length_replicate]; omega)
  have count : (Lax808846Proofs.Imp.Expr.var "len").evalB B t=some (s.vars "len") :=
    evalB_var (by change s.vars "len" < B; omega)
  have write := Lax808846Proofs.Reasoning.Run.assign (x := "len")
    (evalB_bin (op := .add) count (evalB_lit (by omega : 1 < B)) (by change s.vars "len"+1 < B; omega))
  have all := store.seq (write.seq Lax808846Proofs.Reasoning.Run.skip)
  exact all.mono (by change 1+1+arg.size+(1+3+1) ≤ arg.size+7; omega)

def binaryDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | d+1,x => Nat.land x 1::binaryDigits d (x/2)

theorem binaryDigits_length (d n : ℕ) : (binaryDigits d n).length=d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [binaryDigits,ih]

theorem binaryDigits_correct (d n : ℕ) :
    binaryDigits d n = wordCode (bitWord (labelOf d n)) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have first : Nat.land n 1=(bitLetter (n.testBit 0)).val := by
      have h : Nat.land n 1=n%2 := Nat.and_two_pow_sub_one_eq_mod n 1
      rw [h]
      cases b : n.testBit 0 with
      | false => simpa [bitLetter] using (Nat.mod_two_eq_zero_iff_testBit_zero.mpr b)
      | true => simpa [bitLetter] using (Nat.mod_two_eq_one_iff_testBit_zero.mpr b)
    simp only [binaryDigits,wordCode,bitWord,labelOf,List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [first,ih]
    simp [wordCode,bitWord,labelOf,Function.comp_def,Nat.testBit_div_two]

theorem field_code (d n : ℕ) : wordCode (fieldWord (labelOf d n))=binaryDigits d n++[2] := by
  rw [binaryDigits_correct]
  simp [wordCode,fieldWord]

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.NativeSegment

open Lax808846.Ram
open BackreferenceMatching.Expected

/-- Execute a straight sequence of real RAM instructions without fetching.
The fetch theorem below embeds it at any physical program address. -/
def execute (w : ℕ) : Program → State → Option State
  | [],s => some s
  | i::ops,s => (i.effect w s).bind (execute w ops)

theorem execute_append (w : ℕ) (xs ys : Program) (s : State) :
    execute w (xs++ys) s=(execute w xs s).bind (execute w ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    change (i.effect w s).bind _=((i.effect w s).bind _).bind _
    cases st : i.effect w s with
    | none => simp [st]
    | some t => simpa [st] using ih t

def sequential : Instr → Bool
  | .jump _ | .jzero .. | .jeof _ | .halt => false
  | _ => true

theorem next_pc {w : ℕ} {i : Instr} {s t : State} (op : sequential i=true) (run : i.effect w s=some t) :
    t.pc=s.pc+1 := by
  cases i <;> simp only [sequential,Bool.false_eq_true] at op <;> try contradiction
  all_goals first
    | exact (Option.some.inj run) ▸ rfl
    | cases hin : s.inp.head? with
      | none => simp [Instr.effect,hin] at run
      | some v => simp only [Instr.effect,hin,Option.map_some,Option.some.injEq] at run; subst t; rfl

def fetches (p : RandomProgram) (start : ℕ) (ops : Program) : Prop :=
  ∀ j i, ops[j]?=some i → p[start+j]?=some (.ordinary i)

theorem embed {p : RandomProgram} {w : ℕ} (xs : Program) {s t : State}
    (ops : ∀ i∈xs, sequential i=true) (fetch : fetches p s.pc xs) (run : execute w xs s=some t) :
    Prefix p w s xs.length t := by
  induction xs generalizing s with
  | nil =>
    have he : s=t := Option.some.inj run
    subst t; exact .nil _
  | cons i xs ih =>
    rcases hstep : i.effect w s with _|u
    · simp [execute,hstep] at run
    · have pc := next_pc (ops i (.head _)) hstep
      have hf : p[s.pc]?=some (.ordinary i) := by simpa using fetch 0 i rfl
      have rest : fetches p u.pc xs := by
        intro j op hj
        have eq : u.pc+j=s.pc+(j+1) := by omega
        rw [eq]
        exact fetch (j+1) op (by simpa only [List.getElem?_cons_succ] using hj)
      exact .cons hf hstep (ih (fun op h => ops op (.tail _ h)) rest (by simpa [execute,hstep] using run))

theorem Prefix.concat {p : RandomProgram} {w a b : ℕ} {s t u : State}
    (first : Prefix p w s a t) (second : Prefix p w t b u) : Prefix p w s (a+b) u := by
  induction first with
  | nil => simpa using second
  | @cons s v t i k hf hs _ ih =>
    simpa only [Nat.succ_add] using Prefix.cons hf hs (ih second)

def update (w : ℕ) (s : State) (steps cell val : ℕ) : State :=
  {s with pc := s.pc+steps,mem := setCell w s.mem cell val}

theorem set_shadow (w : ℕ) (mem : ℕ → ℕ) (i a b : ℕ) :
    setCell w (setCell w mem i a) i b = setCell w mem i b := by
  funext j
  by_cases eq : j=i%2^w <;> simp [setCell,eq]

theorem set_read {w r : ℕ} (hr : r < 2^w) (m : ℕ → ℕ) (v : ℕ) :
    setCell w m r v r=v%2^w := by simp [setCell,Nat.mod_eq_of_lt hr]

theorem set_other {w r a : ℕ} (hr : r < 2^w) (diff : a≠r) (m : ℕ → ℕ) (v : ℕ) :
    setCell w m r v a=m a := by simp [setCell,Nat.mod_eq_of_lt hr,diff]

end BackreferenceMatching.NativeSegment
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open NativeSegment

variable {g h : ℕ}

def located (L : MemoryLayout g h) (i : ℕ) (s : State) :=
  update h s 4 addr (L.ram i)

def loaded (L : MemoryLayout g h) (i dst : ℕ) (s : State) (data : ℕ → ℕ) :=
  update h (located L i s) 1 dst (data (i%2^g))

def stored (L : MemoryLayout g h) (i src : ℕ) (s : State) :=
  let t := update h (located L i s) 1 value (s.mem src%2^g)
  update h t 1 (L.ram i) (s.mem src%2^g)

theorem locate_exec {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i : ℕ) :
    execute h (locate i) s = some (located L i s) := by
  have cap := L.registers_fit
  have hm : mask < 2^h := by unfold mask; omega
  have ha : addr < 2^h := by unfold addr; omega
  have hs : spacing < 2^h := by unfold spacing; omega
  have hb : memoryBase < 2^h := by unfold memoryBase; omega
  have maskval : s.mem mask=2^g-1 := fr.control mask (Or.inl (by decide))
  have spacingval : s.mem spacing=L.pitch := fr.control spacing (Or.inr rfl)
  have baseval : s.mem memoryBase=L.ramBase := fr.control memoryBase (Or.inl (by decide))
  have prod : L.pitch*(i%2^g) < 2^h := by
    have fit := L.ram_fits i
    unfold MemoryLayout.ram VirtualWord.strided at fit
    omega
  have smallFit : i%2^g < 2^h := (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  have masked : Nat.land (i%2^h) (2^g-1)=i%2^g := VirtualWord.mask_result L.widths i
  have addressEq : L.pitch*(i%2^g)+L.ramBase=L.ram i := Nat.add_comm _ _
  simp only [locate,execute,Instr.effect,Option.bind,located,update,
    Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hb,
    set_read ha,set_other ha (by decide : mask≠addr),set_other ha (by decide : spacing≠addr),
    set_other ha (by decide : memoryBase≠addr),maskval,spacingval,baseval,
    masked,Nat.mod_eq_of_lt smallFit,Nat.mod_eq_of_lt prod,set_shadow,addressEq]

theorem located_frame {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i : ℕ) : L.Frame n pos (located L i s).mem data input :=
  fr.scratch (by decide : 6 ≤ addr) (by decide : addr ≤ 9)

theorem get_exec {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i dst : ℕ) :
    execute h (get i dst) s=some (loaded L i dst s data) := by
  have cap := L.registers_fit
  have ha : addr < 2^h := by unfold addr; omega
  have fit := L.ram_fits i
  have diff : L.ram i≠addr := by have := L.ram_registers i; unfold addr; omega
  rw [get,execute_append,locate_exec fr]
  simp only [execute,Option.bind,Instr.effect,located,loaded,update,Nat.mod_eq_of_lt ha,
    set_read ha,Nat.mod_eq_of_lt fit,set_other ha diff,fr.memory]

theorem loaded_frame {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i dst : ℕ) (lo : 6 ≤ dst) (hi : dst ≤ 9) :
    L.Frame n pos (loaded L i dst s data).mem data input :=
  (located_frame fr i).scratch lo hi

theorem loaded_value {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i dst : ℕ) (hi : dst ≤ 9) :
    (loaded L i dst s data).mem dst=data (i%2^g) := by
  have cap := L.registers_fit
  have hd : dst < 2^h := by omega
  have fit := (fr.bounded i).trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  simp only [loaded,update,set_read hd,Nat.mod_eq_of_lt fit]

theorem loaded_other {L : MemoryLayout g h} (s : State) (data : ℕ → ℕ) (i dst r : ℕ)
    (hi : dst ≤ 9) (h1 : r≠addr) (h2 : r≠dst) : (loaded L i dst s data).mem r=s.mem r := by
  have cap := L.registers_fit
  have hd : dst < 2^h := by omega
  have ha : addr < 2^h := by unfold addr; omega
  simp only [located,loaded,update,set_other hd h2,set_other ha h1]

theorem put_exec {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i src : ℕ) (reg : src ≤ 10) (diff : src≠addr) :
    execute h (put i src) s=some (stored L i src s) := by
  have cap := L.registers_fit
  have ha : addr < 2^h := by unfold addr; omega
  have hv : value < 2^h := by unfold value; omega
  have hm : mask < 2^h := by unfold mask; omega
  have hs : src < 2^h := by omega
  have smallFit : s.mem src%2^g < 2^h := (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  have maskval : s.mem mask=2^g-1 := fr.control mask (Or.inl (by decide))
  have masked : Nat.land (s.mem src) (2^g-1)=s.mem src%2^g := Nat.and_two_pow_sub_one_eq_mod ..
  rw [put,execute_append,locate_exec fr]
  simp only [execute,Option.bind,Instr.effect,located,stored,update,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (L.ram_fits i),
    set_read ha,set_read hv,set_other ha diff,set_other ha (by decide : mask≠addr),
    set_other hv (by decide : addr≠value),maskval,masked,Nat.mod_eq_of_lt smallFit]

theorem stored_frame {L : MemoryLayout g h} {s : State} {n pos : ℕ} {data input : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data input) (i src : ℕ) :
    L.Frame n pos (stored L i src s).mem (setCell g data i (s.mem src)) input :=
  ((located_frame fr i).scratch (r := value) (by decide) (by decide)).store i (s.mem src)

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open NativeSegment

inductive ALU where
  | add | sub | mul | div | band | shiftl

def ALU.instr : ALU → ℕ → ℕ → ℕ → Instr
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .band => .and
  | .shiftl => .shiftl

def ALU.eval : ALU → ℕ → ℕ → ℕ
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .div,x,y => x/y
  | .band,x,y => Nat.land x y
  | .shiftl,x,y => x*2^y

theorem ALU.effect (op : ALU) (h a b c : ℕ) (s : State) :
    (op.instr a b c).effect h s=some (update h s 1 a (op.eval (s.mem (b%2^h)) (s.mem (c%2^h)))) := by
  cases op <;> rfl

variable {g h : ℕ}

def binaryWork (L : MemoryLayout g h) (op : ALU) (b c : ℕ) (s : State) (data : ℕ → ℕ) :=
  let l := loaded L b left s data
  let r := loaded L c right l data
  update h r 1 value (op.eval (data (b%2^g)) (data (c%2^g)))

def binaryEnd (L : MemoryLayout g h) (op : ALU) (a b c : ℕ) (s : State) (data : ℕ → ℕ) :=
  stored L a value (binaryWork L op b c s data)

theorem binaryWork_frame {L : MemoryLayout g h} {n pos : ℕ} {data input : ℕ → ℕ}
    {s : State} (fr : L.Frame n pos s.mem data input) (op : ALU) (b c : ℕ) :
    L.Frame n pos (binaryWork L op b c s data).mem data input :=
  ((loaded_frame (loaded_frame fr b left (by decide) (by decide)) c right (by decide) (by decide))).scratch
    (r := value) (by decide) (by decide)

theorem binary_exec {L : MemoryLayout g h} {n pos : ℕ} {data input : ℕ → ℕ} {s : State}
    (fr : L.Frame n pos s.mem data input) (op : ALU) (a b c : ℕ) :
    execute h (binary op.instr a b c) s=some (binaryEnd L op a b c s data) := by
  let l := loaded L b left s data
  let r := loaded L c right l data
  have lf : L.Frame n pos l.mem data input := loaded_frame fr b _ (by decide) (by decide)
  have leftVal : r.mem left=data (b%2^g) := (loaded_other l data c right left (by decide) (by decide) (by decide)).trans
    (loaded_value fr b left (by decide))
  have rightVal : r.mem right=data (c%2^g) := loaded_value lf c right (by decide)
  have cap := L.registers_fit
  have hl : left < 2^h := by unfold left; omega
  have hr : right < 2^h := by unfold right; omega
  have atOp : (op.instr value left right).effect h r=some (binaryWork L op b c s data) := by
    rw [op.effect,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr,leftVal,rightVal]
    rfl
  have tail := put_exec (binaryWork_frame fr op b c) a value (by decide) (by decide)
  rw [binary,List.append_assoc,List.append_assoc,execute_append,get_exec fr,Option.bind]
  change execute h (get c right++([op.instr value left right]++put a value)) l=_
  rw [execute_append,get_exec lf,Option.bind]
  change ((op.instr value left right).effect h r).bind (execute h (put a value))=_
  rw [atOp,Option.bind]
  exact tail

theorem set_reduced {g h : ℕ} (width : g≤h) (data : ℕ → ℕ) (a v : ℕ) :
    setCell g data a (v%2^h)=setCell g data a v := by
  funext i
  simp [setCell,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 width)]

theorem binary_frame {L : MemoryLayout g h} {n pos : ℕ} {data input : ℕ → ℕ} {s : State}
    (fr : L.Frame n pos s.mem data input) (op : ALU) (a b c : ℕ) :
    L.Frame n pos (binaryEnd L op a b c s data).mem
      (setCell g data a (op.eval (data (b%2^g)) (data (c%2^g)))) input := by
  have ht := stored_frame (binaryWork_frame fr op b c) a value
  have cap := L.registers_fit
  have hv : value < 2^h := by unfold value; omega
  simpa only [binaryEnd,binaryWork,update,set_read hv,set_reduced L.widths] using ht

theorem binary_pc (L : MemoryLayout g h) (op : ALU) (a b c : ℕ) (s : State) (data : ℕ → ℕ) :
    (binaryEnd L op a b c s data).pc=s.pc+(binary op.instr a b c).length := by
  rfl

theorem binary_output (L : MemoryLayout g h) (op : ALU) (a b c : ℕ) (s : State) (data : ℕ → ℕ) :
    (binaryEnd L op a b c s data).out=s.out := rfl

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open Expected NativeSegment

def hostCode (before program : RandomProgram) := before++lowerFrom before.length 0 program

def consumed (u : State) := u.input.length-u.inp.length
def source (u : State) (i : ℕ) := u.input[i]?.getD 0

structure Mirror {g h : ℕ} (L : MemoryLayout g h) (u s : State) : Prop where
  lengthFits : u.input.length < 2^g
  remaining : u.inp=u.input.drop (consumed u)
  frame : L.Frame u.input.length (consumed u) s.mem u.mem (source u)
  output : s.out=u.out

def Aligned {g h : ℕ} (L : MemoryLayout g h) (base : ℕ) (u s : State) : Prop :=
  Mirror L u s ∧ s.pc=label base u.pc

theorem missing_fetch (before guest : RandomProgram) (pc : ℕ) (miss : guest[pc]?=none) :
    (hostCode before guest)[label before.length pc]?=none := by
  apply List.getElem?_eq_none_iff.mpr
  have ix := List.getElem?_eq_none_iff.mp miss
  simp only [hostCode,List.length_append,lower_length,label]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left stride ix) _

theorem seq_pc {h : ℕ} {s t : State} (xs : Lax808846.Ram.Program)
    (seq : ∀ i∈xs, sequential i=true) (run : execute h xs s=some t) :
    t.pc=s.pc+xs.length := by
  induction xs generalizing s with
  | nil => cases Option.some.inj run; simp
  | cons i xs ih =>
    rcases he : i.effect h s with _|v
    · simp [execute,he] at run
    · have pc := next_pc (seq i (.head _)) he
      have endPc := ih (fun a ha => seq a (.tail _ ha)) (by simpa [execute,he] using run)
      simp only [List.length_cons]; omega

/-- A deterministic part of a virtual instruction jumps either to the
following guest instruction or to its specified target label. -/
theorem finish_block (before guest : RandomProgram) {pc off target h : ℕ} {op : RandomInstr}
    (hi : guest[pc]?=some op) (xs : Lax808846.Ram.Program) {s t : State}
    (atPC : s.pc=label before.length pc+off)
    (region : ∀ k i, (xs++[.jump target])[k]?=some i →
      (fragment before.length pc op)[off+k]?=some (.ordinary i))
    (seq : ∀ i∈xs, sequential i=true) (run : execute h xs s=some t) :
    Prefix (hostCode before guest) h s (xs.length+1) {t with pc := target} := by
  have f (j : ℕ) (i : Instr) (hj : (xs++[.jump target])[j]?=some i) :
      (hostCode before guest)[s.pc+j]?=some (.ordinary i) := by
    rw [atPC,Nat.add_assoc]
    exact fetch before guest pc (off+j) op _ hi (region j i hj)
  have pre : fetches (hostCode before guest) s.pc xs := by
    intro j i hj
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    exact f j i (by rwa [List.getElem?_append_left lt])
  have loc := seq_pc xs seq run
  have jump : (hostCode before guest)[t.pc]?=some (.ordinary (.jump target)) := by
    rw [loc]
    exact f xs.length _ (by simp)
  have back : Prefix (hostCode before guest) h t 1 {t with pc := target} :=
    .cons jump rfl (.nil _)
  exact NativeSegment.Prefix.concat (embed xs seq pre run) back

/-- Region witness for instructions whose straight-line body occupies the
start of a virtual block. -/
theorem at_start {base pc dest : ℕ} {op : RandomInstr} (xs : Lax808846.Ram.Program)
    (shape : fragment base pc op=ordinary (xs++[.jump dest])) :
    ∀ k i, (xs++[.jump dest])[k]?=some i → (fragment base pc op)[0+k]?=some (.ordinary i) := by
  intro k i hit
  simp only [shape,ordinary,Nat.zero_add,List.getElem?_map,hit,Option.map_some]

theorem jumped {g h : ℕ} {L : MemoryLayout g h} {u s : State} {next target : ℕ}
    (rel : Mirror L u s) :
    Mirror L {u with pc := next} {s with pc := target} :=
  ⟨rel.lengthFits,rel.remaining,rel.frame,rel.output⟩

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open Expected NativeSegment

variable {g h : ℕ}

def Executes (L : MemoryLayout g h) (before guest : RandomProgram) (s u' : State) : Prop :=
  ∃ k s', Prefix (hostCode before guest) h s (k+1) s' ∧ k+1 ≤ stride ∧ Aligned L before.length u' s'

theorem Mirror.writeData {L : MemoryLayout g h} {u s t : State} (hr : Mirror L u s)
    (data : ℕ → ℕ) {pc : ℕ} (fr : L.Frame u.input.length (consumed u) t.mem data (source u))
    (out : t.out=u.out) : Mirror L {u with pc := pc,mem := data} t :=
  ⟨hr.lengthFits,hr.remaining,fr,out⟩

theorem relay (L : MemoryLayout g h) (before guest : RandomProgram) {u s t u' : State} {op : RandomInstr}
    (rel : Aligned L before.length u s) (hi : guest[u.pc]?=some op)
    (xs : Lax808846.Ram.Program)
    (shape : fragment before.length u.pc op=ordinary (xs++[.jump (label before.length u'.pc)]))
    (seq : ∀ i∈xs, sequential i=true) (run : execute h xs s=some t) (endRel : Mirror L u' t) :
    Executes L before guest s u' := by
  have endRun := finish_block before guest (off := 0) hi xs (by simpa only [Nat.add_zero] using rel.2)
    (at_start xs shape) seq run
  have len := fragment_length before.length u.pc op
  rw [shape] at len
  simp only [ordinary,List.length_map,List.length_append,List.length_singleton] at len
  exact ⟨xs.length,_,endRun,len,⟨endRel.lengthFits,endRel.remaining,endRel.frame,endRel.output⟩,rfl⟩

theorem arithmetic_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (op : ALU) (a b c : ℕ)
    (hi : guest[u.pc]?=some (.ordinary (op.instr a b c))) :
    Executes L before guest s (update g u 1 a (op.eval (u.mem (b%2^g)) (u.mem (c%2^g)))) := by
  apply relay L before guest rel hi (binary op.instr a b c)
  · cases op <;> rfl
  · cases op <;> simp [ALU.instr,binary,get,put,locate,sequential]
  · exact binary_exec rel.1.frame op a b c
  · exact rel.1.writeData _ (binary_frame rel.1.frame op a b c) rel.1.output

theorem literal_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a n : ℕ) (hi : guest[u.pc]?=some (.ordinary (.set a n))) :
    Executes L before guest s (update g u 1 a n) := by
  let t := update h s 1 value n
  have ft : L.Frame u.input.length (consumed u) t.mem u.mem (source u) :=
    rel.1.frame.scratch (r := value) (by decide) (by decide)
  have cap := L.registers_fit
  have hv : value < 2^h := by unfold value; omega
  have hn : t.mem value=n%2^h := set_read hv _ _
  apply relay L before guest rel hi ([.set value n]++put a value)
  · rfl
  · simp [put,locate,sequential]
  · exact put_exec ft a value (by decide) (by decide)
  · apply rel.1.writeData (t := stored L a value t) _ _ rel.1.output
    simpa only [hn,set_reduced L.widths] using stored_frame ft a value

theorem length_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a : ℕ) (hi : guest[u.pc]?=some (.ordinary (.inputLength a))) :
    Executes L before guest s (update g u 1 a u.input.length) := by
  have len : s.mem inputLen=u.input.length := rel.1.frame.control inputLen (Or.inl (by decide))
  apply relay L before guest rel hi (put a inputLen)
  · rfl
  · simp [put,locate,sequential]
  · exact put_exec rel.1.frame a inputLen (by decide) (by decide)
  · apply rel.1.writeData (t := stored L a inputLen s) _ _ rel.1.output
    simpa only [len] using stored_frame rel.1.frame a inputLen

theorem not_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a b : ℕ) (hi : guest[u.pc]?=some (.ordinary (.not a b))) :
    Executes L before guest s (update g u 1 a (2^g-1-u.mem (b%2^g))) := by
  let t := loaded L b left s u.mem
  let v := 2^g-1-u.mem (b%2^g)
  let w := update h t 1 value v
  have ft : L.Frame u.input.length (consumed u) t.mem u.mem (source u) :=
    loaded_frame rel.1.frame b left (by decide) (by decide)
  have fw : L.Frame u.input.length (consumed u) w.mem u.mem (source u) :=
    ft.scratch (r := value) (by decide) (by decide)
  have cap := L.registers_fit
  have hl : left < 2^h := by unfold left; omega
  have hm : mask < 2^h := by unfold mask; omega
  have hv : value < 2^h := by unfold value; omega
  have m : t.mem mask=2^g-1 := ft.control mask (Or.inl (by decide))
  have l : t.mem left=u.mem (b%2^g) := loaded_value rel.1.frame b left (by decide)
  have comp : (Instr.sub value mask left).effect h t=some w := by
    simp only [Instr.effect,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hl,m,l,w,update,v]
  have mem : w.mem value=v%2^h := set_read hv _ _
  apply relay L before guest rel hi (get b left++[.sub value mask left]++put a value)
  · rfl
  · simp [get,put,locate,sequential]
  · rw [List.append_assoc,execute_append,get_exec rel.1.frame,Option.bind]
    change ((Instr.sub value mask left).effect h t).bind (execute h (put a value))=_
    rw [comp,Option.bind]
    exact put_exec fw a value (by decide) (by decide)
  · apply rel.1.writeData (t := stored L a value w) _ _ rel.1.output
    simpa only [mem,set_reduced L.widths] using stored_frame fw a value

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram Expected NativeSegment

variable {g h : ℕ}

theorem halt_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (hi : guest[u.pc]?=some (.ordinary .halt)) :
    Terminal (hostCode before guest) h s := by
  have f : (hostCode before guest)[s.pc]?=some (.ordinary .halt) := by
    rw [rel.2]; exact fetch before guest u.pc 0 _ _ hi rfl
  exact ⟨0,by simp [randomStep,f,Instr.effect]⟩

/-- A uniform host word supplies its low guest-width bits, with a genuine
draw instruction followed by the deterministic write back to guest memory. -/
theorem draw_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a : ℕ) (hi : guest[u.pc]?=some (.draw a)) :
    (hostCode before guest)[s.pc]?=some (.draw value) ∧ ∀ b : Fin (2^h),
      ∃ k t, Prefix (hostCode before guest) h (afterDraw h s value b.val) k t ∧ k+1 ≤ stride ∧
        Aligned L before.length (afterDraw g u a (b.val%2^g)) t := by
  constructor
  · rw [rel.2]; exact fetch before guest u.pc 0 _ _ hi rfl
  intro b
  let v := afterDraw h s value b.val
  have fv : L.Frame u.input.length (consumed u) v.mem u.mem (source u) :=
    rel.1.frame.scratch (by decide : 6 ≤ value) (by decide : value ≤ 9)
  have cap := L.registers_fit
  have hv : value < 2^h := by unfold value; omega
  have val : v.mem value=b.val := (set_read hv _ _).trans (Nat.mod_eq_of_lt b.isLt)
  have run := finish_block before guest (off := 1) (target := label before.length (u.pc+1)) hi
    (put a value) (s := v) (by change s.pc+1=_; rw [rel.2])
    (by intro k i hit
        rw [Nat.add_comm 1 k]
        change ((put a value++[Instr.jump (label before.length (u.pc+1))]).map RandomInstr.ordinary)[k]?=_
        simp only [List.getElem?_map,hit,Option.map_some])
    (by simp [put,locate,sequential]) (put_exec fv a value (by decide) (by decide))
  refine ⟨_,_,run,by change 8≤20; decide,⟨rel.1.lengthFits,rel.1.remaining,?_,rel.1.output⟩,rfl⟩
  change L.Frame u.input.length (consumed u) (stored L a value v).mem (setCell g u.mem a (b.val%2^g)) (source u)
  simpa only [val,set_reduced (le_refl g)] using stored_frame fv a value

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open NativeSegment Expected

variable {g h : ℕ}

def indexOpsAt (baseReg reg : ℕ) : Lax808846.Ram.Program := [.mul addr spacing reg,.add addr baseReg addr]

theorem index_exec_at {L : MemoryLayout g h} {s : State} {n pos baseReg baseVal reg x : ℕ} {data inp : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data inp) (hr : baseReg ≤ 10) (ne : baseReg≠addr)
    (regBound : reg ≤ 10) (base : s.mem baseReg=baseVal) (leftVal : s.mem reg=x) (fit : baseVal+L.pitch*x < 2^h) :
    execute h (indexOpsAt baseReg reg) s=some (update h s 2 addr (baseVal+L.pitch*x)) := by
  have cap := L.registers_fit
  have hb : baseReg < 2^h := by omega
  have ha : addr < 2^h := by unfold addr; omega
  have hs : spacing < 2^h := by unfold spacing; omega
  have hl : reg < 2^h := by omega
  have pitch : s.mem spacing=L.pitch := fr.control spacing (Or.inr rfl)
  have mulfit : L.pitch*x < 2^h := by omega
  simp only [indexOpsAt,execute,Option.bind,Instr.effect,update,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ha,set_read ha,set_other ha ne,pitch,base,leftVal,
    Nat.mod_eq_of_lt mulfit,set_shadow]

abbrev indexOps (baseReg : ℕ) := indexOpsAt baseReg left

theorem index_exec {L : MemoryLayout g h} {s : State} {n pos baseReg baseVal x : ℕ} {data inp : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data inp) (hr : baseReg ≤ 10) (ne : baseReg≠addr)
    (base : s.mem baseReg=baseVal) (leftVal : s.mem left=x) (fit : baseVal+L.pitch*x < 2^h) :
    execute h (indexOps baseReg) s=some (update h s 2 addr (baseVal+L.pitch*x)) :=
  index_exec_at fr hr ne (by decide : left ≤ 10) base leftVal fit

def inputReg (fromInput : Bool) : ℕ := if fromInput then inputBase else memoryBase
def indexed (L : MemoryLayout g h) (fromInput : Bool) (s : State) (x : ℕ) :=
  update h s 2 addr (if fromInput then L.rom x else L.ram x)

theorem indexed_exec {L : MemoryLayout g h} {s : State} {n pos x : ℕ} {data inp : ℕ → ℕ}
    (fr : L.Frame n pos s.mem data inp) (fromInput : Bool) (he : s.mem left=x) (hx : x < 2^g) :
    execute h (indexOps (inputReg fromInput)) s=some (indexed L fromInput s x) := by
  cases fromInput with
  | false =>
    have fit := L.ram_fits x
    simp only [MemoryLayout.ram,VirtualWord.strided,Nat.mod_eq_of_lt hx] at fit
    have run := index_exec fr (baseReg := memoryBase) (by decide) (by decide)
      (show s.mem memoryBase=L.ramBase from fr.control memoryBase (Or.inl (by decide))) he fit
    simpa only [inputReg,indexed,Bool.false_eq_true,if_false,MemoryLayout.ram,VirtualWord.strided,Nat.mod_eq_of_lt hx] using run
  | true =>
    have fit := L.rom_fits x
    simp only [MemoryLayout.rom,VirtualWord.strided,Nat.mod_eq_of_lt hx] at fit
    have run := index_exec fr (baseReg := inputBase) (by decide) (by decide)
      (show s.mem inputBase=L.romBase from fr.control inputBase (Or.inl (by decide))) he fit
    simpa only [inputReg,indexed,if_true,MemoryLayout.rom,VirtualWord.strided,Nat.mod_eq_of_lt hx] using run

def loadIndirect (fromInput : Bool) (a b : ℕ) : Lax808846.Ram.Program :=
  get b left++(indexOps (inputReg fromInput)++([.load value addr]++put a value))

def indirectInstr (fromInput : Bool) (a b : ℕ) : Instr := if fromInput then .inputLoad a b else .load a b

def rawValue (u : State) (fromInput : Bool) (x : ℕ) := if fromInput then source u x else u.mem x

theorem indirect_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (fromInput : Bool) (a b : ℕ)
    (hi : guest[u.pc]?=some (.ordinary (indirectInstr fromInput a b))) :
    let x := u.mem (b%2^g)
    Executes L before guest s (update g u 1 a (rawValue u fromInput (x%2^g))) := by
  intro x
  let t := loaded L b left s u.mem
  let v := indexed L fromInput t x
  let target := if fromInput then L.rom x else L.ram x
  let raw := rawValue u fromInput (x%2^g)
  let w := update h v 1 value (raw%2^g)
  have cap := L.registers_fit
  have ha : addr < 2^h := by unfold addr; omega
  have hv : value < 2^h := by unfold value; omega
  have hx : x < 2^g := rel.1.frame.bounded b
  have ft : L.Frame u.input.length (consumed u) t.mem u.mem (source u) :=
    loaded_frame rel.1.frame b left (by decide) (by decide)
  have fv : L.Frame u.input.length (consumed u) v.mem u.mem (source u) := ft.scratch (r := addr) (by decide) (by decide)
  have fw : L.Frame u.input.length (consumed u) w.mem u.mem (source u) := fv.scratch (r := value) (by decide) (by decide)
  have leftVal : t.mem left=x := loaded_value rel.1.frame b left (by decide)
  have fit : target < 2^h := by cases fromInput <;> first | exact L.ram_fits _ | exact L.rom_fits _
  have atAddr : v.mem addr=target := (set_read ha _ _).trans (Nat.mod_eq_of_lt fit)
  have lookup : v.mem target=raw%2^g := by
    cases fromInput with
    | true => exact fv.tape x
    | false => exact (fv.memory x).trans (Nat.mod_eq_of_lt (fv.bounded x)).symm
  have oneLoad : (Instr.load value addr).effect h v=some w := by
    simp only [Instr.effect,w,update,Nat.mod_eq_of_lt ha,atAddr,Nat.mod_eq_of_lt fit,lookup]
  have wordFit : raw%2^g < 2^h := (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  have val : w.mem value=raw%2^g := (set_read hv _ _).trans (Nat.mod_eq_of_lt wordFit)
  apply relay L before guest rel hi (loadIndirect fromInput a b)
  · cases fromInput <;> rfl
  · cases fromInput <;> simp [loadIndirect,indexOps,indexOpsAt,get,put,locate,inputReg,sequential]
  · rw [loadIndirect,execute_append,get_exec rel.1.frame,Option.bind,execute_append,indexed_exec ft fromInput leftVal hx,Option.bind]
    change ((Instr.load value addr).effect h v).bind (execute h (put a value))=_
    rw [oneLoad,Option.bind]
    exact put_exec fw a value (by decide) (by decide)
  · apply rel.1.writeData (t := stored L a value w) _ _ rel.1.output
    simpa only [val,set_reduced (le_refl g)] using stored_frame fw a value

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open NativeSegment Expected

variable {g h : ℕ}

theorem jump_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (dest : ℕ) (hi : guest[u.pc]?=some (.ordinary (.jump dest))) :
    Executes L before guest s {u with pc := dest} := by
  apply relay L before guest rel hi []
  · rfl
  · simp
  · rfl
  · exact jumped (target := s.pc) rel.1

private theorem branch_relay (L : MemoryLayout g h) (before guest : RandomProgram) {u s t : State}
    (rel : Aligned L before.length u s) {op : RandomInstr} (hi : guest[u.pc]?=some op)
    (xs : Lax808846.Ram.Program) (reg yes no : ℕ)
    (shape : fragment before.length u.pc op=ordinary (xs++[.jzero reg (label before.length yes),.jump (label before.length no)]))
    (seq : ∀ i∈xs, sequential i=true) (run : execute h xs s=some t) (endRel : Mirror L u t) :
    Executes L before guest s {u with pc := if t.mem (reg%2^h)=0 then yes else no} := by
  let test := Instr.jzero reg (label before.length yes)
  let next := Instr.jump (label before.length no)
  have f (j : ℕ) (i : Instr) (hit : (xs++[test,next])[j]?=some i) :
      (hostCode before guest)[s.pc+j]?=some (.ordinary i) := by
    rw [rel.2]
    exact fetch before guest u.pc j op _ hi (by
      rw [shape]; change ((xs++[test,next]).map RandomInstr.ordinary)[j]?=_
      simp only [List.getElem?_map,hit,Option.map_some])
  have pre := embed xs seq (p := hostCode before guest) (by
    intro j i hx
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    exact f j i (by rwa [List.getElem?_append_left lt])) run
  have loc : t.pc=s.pc+xs.length := seq_pc xs seq run
  have testFetch : (hostCode before guest)[t.pc]?=some (.ordinary test) := by
    rw [loc]; exact f xs.length _ (by simp)
  have jumpFetch : (hostCode before guest)[t.pc+1]?=some (.ordinary next) := by
    rw [loc,Nat.add_assoc]
    apply f
    rw [List.getElem?_append_right (by omega),show xs.length+1-xs.length=1 by omega]; rfl
  have lim := fragment_length before.length u.pc op
  rw [shape] at lim
  simp only [ordinary,List.length_map,List.length_append,List.length_cons,List.length_nil] at lim
  by_cases zero : t.mem (reg%2^h)=0
  · rw [if_pos zero]
    let stop := {t with pc := label before.length yes}
    have hs : test.effect h t=some stop := by simp [test,Instr.effect,zero,stop]
    have one : Prefix (hostCode before guest) h t 1 stop := .cons testFetch hs (.nil _)
    exact ⟨xs.length,stop,NativeSegment.Prefix.concat pre one,by omega,jumped endRel,rfl⟩
  · rw [if_neg zero]
    let pass := {t with pc := t.pc+1}
    let stop := {t with pc := label before.length no}
    have hs : test.effect h t=some pass := by simp [test,Instr.effect,zero,pass]
    have two : Prefix (hostCode before guest) h t 2 stop := .cons testFetch hs
      (.cons (s := pass) jumpFetch rfl (.nil _))
    exact ⟨xs.length+1,stop,(by simpa only [Nat.add_assoc] using NativeSegment.Prefix.concat pre two),by omega,jumped endRel,rfl⟩

theorem jzero_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a dest : ℕ) (hi : guest[u.pc]?=some (.ordinary (.jzero a dest))) :
    Executes L before guest s {u with pc := if u.mem (a%2^g)=0 then dest else u.pc+1} := by
  let t := loaded L a left s u.mem
  have frame := loaded_frame rel.1.frame a left (by decide) (by decide)
  have cap := L.registers_fit
  have bound : left < 2^h := by unfold left; omega
  have v : t.mem (left%2^h)=u.mem (a%2^g) := by rw [Nat.mod_eq_of_lt bound]; exact loaded_value rel.1.frame a left (by decide)
  have go := branch_relay L before guest rel hi (get a left) left dest (u.pc+1) rfl
    (by simp [get,locate,sequential]) (get_exec rel.1.frame a left)
    (show Mirror L u t from ⟨rel.1.lengthFits,rel.1.remaining,frame,rel.1.output⟩)
  change Executes L before guest s {u with pc := if t.mem (left%2^h)=0 then dest else u.pc+1} at go
  rw [v] at go
  exact go

theorem Mirror.unread {L : MemoryLayout g h} {u s : State} (rel : Mirror L u s) :
    u.input.length-consumed u=u.inp.length := by
  have eq := congrArg List.length rel.remaining
  simpa only [List.length_drop] using eq.symm

theorem eof_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (dest : ℕ) (hi : guest[u.pc]?=some (.ordinary (.jeof dest))) :
    Executes L before guest s {u with pc := if u.inp.isEmpty then dest else u.pc+1} := by
  let t := update h s 1 value u.inp.length
  have fr : L.Frame u.input.length (consumed u) t.mem u.mem (source u) := rel.1.frame.scratch (by decide : 6 ≤ value) (by decide)
  have cap := L.registers_fit
  have hl : inputLen < 2^h := by unfold inputLen; omega
  have hc : cursor < 2^h := by unfold cursor; omega
  have hv : value < 2^h := by unfold value; omega
  have len : s.mem inputLen=u.input.length := rel.1.frame.control _ (Or.inl (by decide))
  have loc : s.mem cursor=consumed u := rel.1.frame.control _ (Or.inl (by decide))
  have sub : execute h [.sub value inputLen cursor] s=some t := by
    simp only [execute,Instr.effect,Option.bind,t,update,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hc,len,loc,rel.1.unread]
  have bound : u.inp.length < 2^h := by
    have hlen := rel.1.lengthFits.trans_le (Nat.pow_le_pow_right (by decide) L.widths)
    have rn := rel.1.unread
    omega
  have v : t.mem (value%2^h)=u.inp.length := by rw [Nat.mod_eq_of_lt hv]; exact (set_read hv _ _).trans (Nat.mod_eq_of_lt bound)
  have go := branch_relay L before guest rel hi [.sub value inputLen cursor] value dest (u.pc+1) rfl
    (by simp [sequential]) sub (show Mirror L u t from ⟨rel.1.lengthFits,rel.1.remaining,fr,rel.1.output⟩)
  rw [v] at go
  simpa only [List.isEmpty_iff,List.length_eq_zero_iff] using go

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram Expected NativeSegment

variable {g h : ℕ}

def readBody (a : ℕ) : Lax808846.Ram.Program :=
  indexOpsAt inputBase cursor ++ ([.load value addr,.add cursor cursor one] ++ put a value)

theorem consumed_le (u : State) : consumed u ≤ u.input.length := Nat.sub_le .. 

theorem read_view {L : MemoryLayout g h} {u s : State} (hr : Mirror L u s) {v : ℕ} {vs : List ℕ}
    (hin : u.inp=v::vs) :
    source u (consumed u)=v ∧ consumed u+1≤u.input.length ∧
    u.input.length-vs.length=consumed u+1 ∧ vs=u.input.drop (consumed u+1) := by
  have original := hr.remaining.symm.trans hin
  have head := congrArg (fun w => w[0]?) original
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at head
  have len := hr.unread
  rw [hin,List.length_cons] at len
  have tail := congrArg (List.drop 1) original
  simp only [List.drop_drop,List.drop_succ_cons,List.drop_zero] at tail
  exact ⟨by simp [source,head],by omega,by omega,tail.symm⟩

def advanced (L : MemoryLayout g h) (u s : State) (a v : ℕ) : State :=
  let t := update h s 2 addr (L.rom (consumed u))
  let w := update h t 1 value (v%2^g)
  stored L a value (update h w 1 cursor (consumed u+1))

def readGuest (g : ℕ) (u : State) (a v : ℕ) (vs : List ℕ) : State :=
  {u with pc := u.pc+1,mem := setCell g u.mem a v,inp := vs}

theorem read_body_exec (L : MemoryLayout g h) {u s : State} (hr : Mirror L u s) {v : ℕ} {vs : List ℕ}
    (hin : u.inp=v::vs) (a : ℕ) :
    execute h (readBody a) s=some (advanced L u s a v) ∧
      Mirror L (readGuest g u a v vs) (advanced L u s a v) := by
  obtain ⟨first,pos,next,drop⟩ := read_view hr hin
  let p := consumed u
  let t := update h s 2 addr (L.rom p)
  let w := update h t 1 value (v%2^g)
  let z := update h w 1 cursor (p+1)
  have ph : p < 2^g := (consumed_le u).trans_lt hr.lengthFits
  have nx : p+1 < 2^h := (pos.trans_lt hr.lengthFits).trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  have cap := L.registers_fit
  have ha : addr < 2^h := by unfold addr; omega
  have hv : value < 2^h := by unfold value; omega
  have hc : cursor < 2^h := by unfold cursor; omega
  have ho : one < 2^h := by unfold one; omega
  have reduced := Nat.mod_eq_of_lt ph
  have form : L.rom p=L.romBase+L.pitch*p := by simp only [MemoryLayout.rom,VirtualWord.strided,reduced]
  have fit := L.rom_fits p
  have indexRun : execute h (indexOpsAt inputBase cursor) s=some t := by
    rw [show t=update h s 2 addr (L.romBase+L.pitch*p) by rw [←form]]
    exact index_exec_at hr.frame (by decide) (by decide) (by decide)
      (hr.frame.control inputBase (Or.inl (by decide))) (hr.frame.control cursor (Or.inl (by decide))) (form ▸ fit)
  have ft : L.Frame u.input.length p t.mem u.mem (source u) := hr.frame.scratch (by decide : 6≤addr) (by decide)
  have fw : L.Frame u.input.length p w.mem u.mem (source u) := ft.scratch (by decide : 6≤value) (by decide)
  have fz : L.Frame u.input.length (p+1) z.mem u.mem (source u) := fw.move_cursor nx
  have atAddr : t.mem addr=L.rom p := (set_read ha _ _).trans (Nat.mod_eq_of_lt fit)
  have tape : t.mem (L.rom p)=v%2^g := by rw [ft.tape,reduced]; exact congrArg (·%2^g) first
  have loadOp : (Instr.load value addr).effect h t=some w := by
    simp only [Instr.effect,w,update,Nat.mod_eq_of_lt ha,atAddr,Nat.mod_eq_of_lt fit,tape]
  have cur : w.mem cursor=p := fw.control cursor (Or.inl (by decide))
  have oneVal : w.mem one=1 := fw.control one (Or.inl (by decide))
  have inc : (Instr.add cursor cursor one).effect h w=some z := by
    simp only [Instr.effect,z,update,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt ho,cur,oneVal]
  have rawFit : v%2^g < 2^h := (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  have val : z.mem value=v%2^g := (set_other hc (by decide : value≠cursor) _ _).trans
    ((set_read hv _ _).trans (Nat.mod_eq_of_lt rawFit))
  constructor
  · rw [readBody,execute_append,indexRun,Option.bind]
    change ((Instr.load value addr).effect h t).bind _=_
    rw [loadOp,Option.bind]
    change ((Instr.add cursor cursor one).effect h w).bind _=_
    rw [inc,Option.bind]; exact put_exec fz a value (by decide) (by decide)
  · refine ⟨hr.lengthFits,?_,?_,hr.output⟩
    · change vs=u.input.drop (u.input.length-vs.length)
      rw [next]; exact drop
    · change L.Frame u.input.length (u.input.length-vs.length) (stored L a value z).mem (setCell g u.mem a v) (source u)
      rw [next]; simpa only [val,set_reduced (le_refl g)] using stored_frame fz a value

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram Expected NativeSegment

variable {g h : ℕ}

def tested (h : ℕ) (s : State) (remaining : ℕ) (base : ℕ) : State :=
  {update h s 1 value remaining with pc := if remaining=0 then base+3 else base+2}

theorem read_test (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (hr : Aligned L before.length u s) (a : ℕ) (hi : guest[u.pc]?=some (.ordinary (.read a))) :
    Prefix (hostCode before guest) h s 2 (tested h s u.inp.length s.pc) ∧
      Mirror L u (tested h s u.inp.length s.pc) := by
  let t := update h s 1 value u.inp.length
  have cap := L.registers_fit
  have hl : inputLen < 2^h := by unfold inputLen; omega
  have hc : cursor < 2^h := by unfold cursor; omega
  have hv : value < 2^h := by unfold value; omega
  have len : s.mem inputLen=u.input.length := hr.1.frame.control _ (Or.inl (by decide))
  have loc : s.mem cursor=consumed u := hr.1.frame.control _ (Or.inl (by decide))
  have sub : (Instr.sub value inputLen cursor).effect h s=some t := by
    simp only [Instr.effect,t,update,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hc,len,loc,hr.1.unread]
  have bound : u.inp.length < 2^h := by
    have hlen := hr.1.lengthFits.trans_le (Nat.pow_le_pow_right (by decide) L.widths)
    have rn := hr.1.unread
    omega
  have val : t.mem (value%2^h)=u.inp.length := by rw [Nat.mod_eq_of_lt hv]; exact (set_read hv _ _).trans (Nat.mod_eq_of_lt bound)
  have test : (Instr.jzero value (label before.length u.pc+3)).effect h t=some (tested h s u.inp.length s.pc) := by
    simp only [Instr.effect,val,←hr.2]
    rfl
  have f0 : (hostCode before guest)[s.pc]?=some (.ordinary (.sub value inputLen cursor)) := by
    rw [hr.2]; exact fetch before guest u.pc 0 _ _ hi rfl
  have f1 : (hostCode before guest)[t.pc]?=some (.ordinary (.jzero value (label before.length u.pc+3))) := by
    change (hostCode before guest)[s.pc+1]?=_
    rw [hr.2]; exact fetch before guest u.pc 1 _ _ hi rfl
  exact ⟨.cons f0 sub (.cons f1 test (.nil _)),hr.1.lengthFits,hr.1.remaining,
    hr.1.frame.scratch (by decide : 6≤value) (by decide),hr.1.output⟩

theorem read_stop (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (hr : Aligned L before.length u s) (a : ℕ) (hi : guest[u.pc]?=some (.ordinary (.read a))) (empty : u.inp=[]) :
    ∃ k t, Prefix (hostCode before guest) h s k t ∧ k+1 ≤ stride ∧ Terminal (hostCode before guest) h t ∧ t.out=u.out := by
  obtain ⟨run,rel⟩ := read_test L before guest hr a hi
  let t := tested h s u.inp.length s.pc
  have pc : t.pc=label before.length u.pc+3 := by simp [t,tested,empty,hr.2]
  have op : (hostCode before guest)[t.pc]?=some (.ordinary .halt) := by
    rw [pc]; exact fetch before guest u.pc 3 _ _ hi rfl
  exact ⟨2,t,run,by decide,⟨0,by simp [randomStep,op,Instr.effect]⟩,rel.output⟩

theorem read_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (hr : Aligned L before.length u s) (a : ℕ) (hi : guest[u.pc]?=some (.ordinary (.read a)))
    {v : ℕ} {vs : List ℕ} (hin : u.inp=v::vs) :
    Executes L before guest s (readGuest g u a v vs) := by
  let base := label before.length u.pc
  let target := label before.length (u.pc+1)
  let t := tested h s u.inp.length s.pc
  let z := {t with pc := base+4}
  obtain ⟨pre,rel⟩ := read_test L before guest hr a hi
  have pc : t.pc=base+2 := by simp [t,tested,hin,hr.2,base]
  have branch : (hostCode before guest)[t.pc]?=some (.ordinary (.jump (base+4))) := by
    rw [pc]; exact fetch before guest u.pc 2 _ _ hi rfl
  have jump : Prefix (hostCode before guest) h t 1 z := .cons branch rfl (.nil _)
  have mz : Mirror L u z := ⟨rel.lengthFits,rel.remaining,rel.frame,rel.output⟩
  obtain ⟨body,endRel⟩ := read_body_exec L mz hin a
  let header : Lax808846.Ram.Program := [.sub value inputLen cursor,.jzero value (base+3),.jump (base+4),.halt]
  have region (k i) (hit : (readBody a++[Instr.jump target])[k]?=some i) :
      (fragment before.length u.pc (.ordinary (.read a)))[4+k]?=some (.ordinary i) := by
    change ((header++(readBody a++[Instr.jump target])).map RandomInstr.ordinary)[4+k]?=_
    rw [List.getElem?_map,List.getElem?_append_right (by change 4≤4+k; omega)]
    change Option.map _ ((readBody a++[Instr.jump target])[4+k-4]?)=_
    rw [show 4+k-4=k by omega,hit]; rfl
  have suffix := finish_block before guest (off := 4) (target := target) hi (readBody a)
    (s := z) rfl region (by simp [readBody,indexOpsAt,put,locate,sequential]) body
  have all := NativeSegment.Prefix.concat (NativeSegment.Prefix.concat pre jump) suffix
  exact ⟨13,_,all,by decide,⟨endRel.lengthFits,endRel.remaining,endRel.frame,endRel.output⟩,rfl⟩

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram
open NativeSegment Expected

variable {g h : ℕ}

theorem store_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a b : ℕ) (hi : guest[u.pc]?=some (.ordinary (.store a b))) :
    Executes L before guest s (update g u 1 (u.mem (a%2^g)) (u.mem (b%2^g))) := by
  let x := u.mem (a%2^g)
  let y := u.mem (b%2^g)
  let l := loaded L a left s u.mem
  let r := loaded L b right l u.mem
  let v := indexed L false r x
  let t := update h v 1 (L.ram x) y
  have lf : L.Frame u.input.length (consumed u) l.mem u.mem (source u) :=
    loaded_frame rel.1.frame a left (by decide) (by decide)
  have rf : L.Frame u.input.length (consumed u) r.mem u.mem (source u) :=
    loaded_frame lf b right (by decide) (by decide)
  have vf : L.Frame u.input.length (consumed u) v.mem u.mem (source u) := rf.scratch (r := addr) (by decide) (by decide)
  have rLeft : r.mem left=x := (loaded_other l u.mem b right left (by decide) (by decide) (by decide)).trans
    (loaded_value rel.1.frame a left (by decide))
  have rRight : r.mem right=y := loaded_value lf b right (by decide)
  have cap := L.registers_fit
  have ha : addr < 2^h := by unfold addr; omega
  have hr : right < 2^h := by unfold right; omega
  have dest : v.mem addr=L.ram x := (set_read ha _ _).trans (Nat.mod_eq_of_lt (L.ram_fits x))
  have val : v.mem right=y := (set_other ha (by decide : right≠addr) _ _).trans rRight
  have effect : (Instr.store addr right).effect h v=some t := by
    simp only [Instr.effect,t,update,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hr,dest,val]
  have indexRun : execute h (indexOps memoryBase) r=some v := indexed_exec rf false rLeft (rel.1.frame.bounded a)
  apply relay L before guest rel hi (get a left++(get b right++(indexOps memoryBase++[.store addr right])))
  · rfl
  · simp [get,locate,indexOps,indexOpsAt,sequential]
  · rw [execute_append,get_exec rel.1.frame,Option.bind,execute_append,get_exec lf,Option.bind,
      execute_append,indexRun,Option.bind]
    change ((Instr.store addr right).effect h v).bind some=some t
    rw [effect]; rfl
  · apply rel.1.writeData (t := t) _ _ rel.1.output
    have bound := rel.1.frame.bounded b
    simpa only [t,update,x,y,Nat.mod_eq_of_lt bound] using vf.store x y

theorem write_step (L : MemoryLayout g h) (before guest : RandomProgram) {u s : State}
    (rel : Aligned L before.length u s) (a : ℕ) (hi : guest[u.pc]?=some (.ordinary (.write a))) :
    Executes L before guest s {u with pc := u.pc+1,out := u.out++[u.mem (a%2^g)%2^g]} := by
  let l := loaded L a left s u.mem
  let t := {l with pc := l.pc+1,out := l.out++[u.mem (a%2^g)]}
  have val : l.mem left=u.mem (a%2^g) := loaded_value rel.1.frame a left (by decide)
  have cap := L.registers_fit
  have hl : left < 2^h := by unfold left; omega
  have small := rel.1.frame.bounded a
  have large := small.trans_le (Nat.pow_le_pow_right (by decide) L.widths)
  have out : (Instr.write left).effect h l=some t := by
    simp only [Instr.effect,t,Nat.mod_eq_of_lt hl,val,Nat.mod_eq_of_lt large]
  apply relay L before guest rel hi (get a left++[.write left])
  · rfl
  · simp [get,locate,sequential]
  · rw [execute_append,get_exec rel.1.frame,Option.bind]
    change ((Instr.write left).effect h l).bind some=some t
    rw [out]; rfl
  · exact ⟨rel.1.lengthFits,rel.1.remaining,loaded_frame rel.1.frame a left (by decide) (by decide),
      by change s.out++[_]=u.out++[_]; rw [rel.1.output,Nat.mod_eq_of_lt small]⟩

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram Expected NativeSegment

/-- Execute an entire bounded-word randomized RAM using the two indexed
arrays supplied by the caller. Each guest instruction takes at most twenty
host instructions, for every choice of the random words. -/
theorem block_simulation {g h : ℕ} (L : MemoryLayout g h) (before guest : RandomProgram) :
    BlockSimulation guest (hostCode before guest) g h stride (Aligned L before.length) := by
  refine ⟨L.widths,by decide,fun rel => rel.1.output,?_,?_,?_,?_⟩
  · intro u s rel miss; rw [rel.2]; exact missing_fetch before guest u.pc miss
  · intro u s i rel hi stop
    cases i <;> try solve | simp [Instr.effect] at stop
    case halt =>
      exact ⟨0,s,.nil _,by decide,halt_step L before guest rel hi,rel.1.output⟩
    case read a =>
      cases hin : u.inp with
      | nil => exact read_stop L before guest rel a hi hin
      | cons v vs => simp [Instr.effect,hin] at stop
  · intro u s t i rel hi step
    cases i with
    | set a n =>
      cases Option.some.inj step
      exact literal_step L before guest rel a n hi
    | load a b =>
      cases Option.some.inj step
      exact indirect_step L before guest rel false a b hi
    | store a b =>
      cases Option.some.inj step
      exact store_step L before guest rel a b hi
    | add a b c =>
      cases Option.some.inj step
      exact arithmetic_step L before guest rel .add a b c hi
    | sub a b c =>
      cases Option.some.inj step
      exact arithmetic_step L before guest rel .sub a b c hi
    | mul a b c =>
      cases Option.some.inj step
      exact arithmetic_step L before guest rel .mul a b c hi
    | div a b c =>
      cases Option.some.inj step
      exact arithmetic_step L before guest rel .div a b c hi
    | and a b c =>
      cases Option.some.inj step
      exact arithmetic_step L before guest rel .band a b c hi
    | shiftl a b c =>
      cases Option.some.inj step
      exact arithmetic_step L before guest rel .shiftl a b c hi
    | not a b =>
      cases Option.some.inj step
      exact not_step L before guest rel a b hi
    | jump dest =>
      cases Option.some.inj step
      exact jump_step L before guest rel dest hi
    | jzero a dest =>
      cases Option.some.inj step
      exact jzero_step L before guest rel a dest hi
    | jeof dest =>
      cases Option.some.inj step
      exact eof_step L before guest rel dest hi
    | inputLength a =>
      cases Option.some.inj step
      exact length_step L before guest rel a hi
    | inputLoad a b =>
      cases Option.some.inj step
      exact indirect_step L before guest rel true a b hi
    | write a =>
      cases Option.some.inj step
      exact write_step L before guest rel a hi
    | halt => contradiction
    | read a =>
      cases hin : u.inp with
      | nil => simp [Instr.effect,hin] at step
      | cons v vs =>
        simp only [Instr.effect,hin,List.head?_cons,Option.map_some,List.tail_cons,Option.some.injEq] at step
        subst t; exact read_step L before guest rel a hi hin
  · intro u s a rel hi; exact ⟨value,draw_step L before guest rel a hi⟩

/-- Charge the caller for physically writing the new input and the translated
machine for its subsequent zero-error computation. -/
theorem interpret {g h : ℕ} (L : MemoryLayout g h) (before guest : RandomProgram)
    {x y : List ℕ} {k : ℕ} {s : State} (entry : Prefix (hostCode before guest) h (initState x) k s)
    (rel : Aligned L before.length (initState y) s) {P : Prop} {T : ℝ}
    (algorithm : ExpectedDecision guest g y P T) :
    ExpectedDecision (hostCode before guest) h x P ((k:ℝ)+(stride:ℝ)*T) :=
  (block_simulation L before guest).decision entry rel algorithm

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.Expected

open Lax808846.Ram Lax808846Proofs.Machine

def ordinary (p : Program) : RandomProgram := p.map RandomInstr.ordinary

theorem ordinary_step (p : Program) (w : ℕ) (s : State) (b : Fin (2^w)) :
    randomStep (ordinary p) w s b = step w p s := by
  unfold randomStep ordinary step
  rw [List.getElem?_map]
  cases p[s.pc]? <;> rfl

theorem prefix_of_run {p : Program} {w k : ℕ} {s u : State} (h : run w p k s = some u) :
    Prefix (ordinary p) w s k u := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s=u := Option.some.inj h
    exact .nil _
  | succ k ih =>
    cases hf : p[s.pc]? with
    | none => simp [run,step,hf] at h
    | some i =>
      cases hs : i.effect w s with
      | none => simp [run,step,hf,hs] at h
      | some v =>
        have tail : run w p k v = some u := by simpa [run,step,hf,hs] using h
        exact .cons (by simp [ordinary,hf]) hs (ih tail)

theorem terminal_expected_time {p : Program} {w : ℕ} {s : State} (halt : step w p s = none)
    (h : ℕ) : truncatedTime (ordinary p) w h s ≤ terminalCost p s := by
  cases h with
  | zero => change (0:ℝ) ≤ (terminalCost p s : ℝ); positivity
  | succ h =>
    cases hf : p[s.pc]? with
    | none =>
      have hpc := List.getElem?_eq_none_iff.mp hf
      simp [truncatedTime,ordinary,hf,terminalCost,Nat.not_lt.mpr hpc]
    | some i =>
      have he : i.effect w s = none := by simpa [step,hf] using halt
      simp [truncatedTime,ordinary,hf,he,terminalCost_of_getElem? hf]

/-- Deterministic preprocessing and small-input algorithms embed with their
actual instruction count, including an explicit terminal instruction. -/
theorem ordinary_expected {p : Program} {w k : ℕ} {x o : List ℕ} {claim : Prop}
    (h : RunsTo w p x o k) (hc : CorrectBit claim o) :
    ExpectedDecision (ordinary p) w x claim k := by
  obtain ⟨j,s,run,halt,ho,rfl⟩ := h
  rw [Nat.cast_add]
  apply decision_after_prefix (prefix_of_run run)
  · intro u path _
    cases path with
    | nil => rwa [ho]
    | cons b hs _ => rw [ordinary_step,halt] at hs; contradiction
  · exact terminal_expected_time halt

end BackreferenceMatching.Expected
end

section
namespace BackreferenceMatching.Expected

theorem Prefix.append_code {p q : RandomProgram} {w k : ℕ} {s t : Lax808846.Ram.State} (r : Prefix p w s k t) :
    Prefix (p++q) w s k t := by
  induction r with
  | nil => exact .nil _
  | cons hf he tail ih =>
    apply Prefix.cons _ he ih
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).choose]; exact hf

end BackreferenceMatching.Expected

namespace BackreferenceMatching.Triangle.Machine

open Lax808846.Ram Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Simulation
open Expected NativeSegment VirtualProgram

def interpLayout {g h B : ℕ} (fit : layout.FitsWords B h) (small : 2^g<B) : MemoryLayout g h where
  ramBase := 37
  romBase := 36
  pitch := 7
  pitch_pos := by decide
  ram_low := by decide
  rom_low := by decide
  ram_end := by have sp := fit.span; change 31+7*B≤2^h at sp; omega
  rom_end := by have sp := fit.span; change 31+7*B≤2^h at sp; omega
  separate := by intro i j; unfold VirtualWord.strided; omega

def seeded (h g n : ℕ) (s : State) : State :=
  let a := update h s 1 cursor 0
  let b := update h a 1 mask (2^g-1)
  let c := update h b 1 inputLen n
  let d := update h c 1 memoryBase 37
  let e := update h d 1 inputBase 36
  let f := update h e 1 one 1
  update h f 1 spacing 7

theorem setup_exec {g h n : ℕ} (s : State) (cap : 37 < 2^h)
    (wordVal : s.mem (layout.varAddr "wordMask")=2^g-1)
    (lenVal : s.mem (layout.varAddr "len")=n) :
    execute h setup s=some (seeded h g n s) := by
  change s.mem 30=2^g-1 at wordVal
  change s.mem 29=n at lenVal
  have red (k : ℕ) (hk : k≤37) : k%2^h=k := Nat.mod_eq_of_lt (hk.trans_lt cap)
  change execute h [.set 4 0,.add 0 30 4,.add 3 29 4,.set 1 37,.set 2 36,.set 5 1,.set 10 7] s=_
  simp only [seeded,update,execute,Instr.effect,Option.bind,VirtualProgram.cursor,VirtualProgram.mask,inputLen,
    memoryBase,inputBase,one,spacing,setCell,red 0 (by decide),red 1 (by decide),red 2 (by decide),red 3 (by decide),red 4 (by decide),red 5 (by decide),red 10 (by decide),red 29 (by decide),red 30 (by decide),wordVal,lenVal,Nat.add_zero,Nat.zero_mod]
  rfl

theorem seeded_high {g h n : ℕ} (s : State) (cap : 37<2^h) (i : ℕ) (hi : 11 ≤ i) :
    (seeded h g n s).mem i=s.mem i := by
  have red (k : ℕ) (hk : k≤37) : k%2^h=k := Nat.mod_eq_of_lt (hk.trans_lt cap)
  simp only [seeded,update,setCell,cursor,mask,inputLen,memoryBase,inputBase,one,spacing,
    red 0 (by decide),if_neg (by omega : i≠0),red 1 (by decide),if_neg (by omega : i≠1),red 2 (by decide),if_neg (by omega : i≠2),red 3 (by decide),if_neg (by omega : i≠3),red 4 (by decide),if_neg (by omega : i≠4),red 5 (by decide),if_neg (by omega : i≠5),red 10 (by decide),if_neg (by omega : i≠10)]

theorem seeded_controls {g h n B : ℕ} (s : State) (fit : layout.FitsWords B h) (small : 2^g<B) (len : n<2^g)
    (r : ℕ) (fixed : MemoryLayout.fixed r) :
    (seeded h g n s).mem r=(interpLayout fit small).controls n 0 r := by
  have L := interpLayout fit small
  have span := fit.span
  change 31+7*B≤2^h at span
  have cap : 37<2^h := by have := fit.one_lt; omega
  have range : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=10 := by unfold MemoryLayout.fixed spacing at fixed; omega
  have red (k : ℕ) (hk : k≤37) : k%2^h=k := Nat.mod_eq_of_lt (hk.trans_lt cap)
  have m : 2^g-1 < 2^h := by have := fit.bound; omega
  have nn : n < 2^h := by have := fit.bound; omega
  rcases range with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [seeded,update,setCell,cursor,mask,inputLen,memoryBase,inputBase,one,spacing,
      MemoryLayout.controls,interpLayout,red 0 (by decide),red 1 (by decide),red 2 (by decide),red 3 (by decide),red 4 (by decide),red 5 (by decide),red 7 (by decide),red 10 (by decide),red 36 (by decide),red 37 (by decide),Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt nn]

theorem pad_get (xs : List ℕ) (B i : ℕ) :
    (xs++List.replicate B 0).getD i 0=xs[i]?.getD 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i<xs.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none_iff.mpr (by omega : xs.length ≤ i)]
    by_cases rem : i-xs.length<B <;> simp [List.getElem?_replicate,rem]

theorem setup_mirror {g h B : ℕ} (fit : layout.FitsWords B h) (small : 2^g<B)
    (s : State) (e : Env) (xs : List ℕ) (rep : Lax808846Proofs.Simulation.Represents layout e s)
    (buffer : Buffer B xs e) (empty : e.arrs "guest"=List.replicate B 0) (out : e.out=[])
    (len : xs.length<2^g) (vals : ∀ v∈xs, v<2^g) :
    Mirror (interpLayout fit small) (initState xs) (seeded h g xs.length s) := by
  let L := interpLayout fit small
  have sp := fit.span
  change 31+7*B≤2^h at sp
  have cap : 37<2^h := by have := fit.one_lt; omega
  have zero : consumed (initState xs)=0 := by simp [consumed,initState]
  refine ⟨len,by rw [zero]; rfl,?_,rep.out.trans out⟩
  rw [zero]
  constructor
  · exact seeded_controls s fit small len
  · intro i
    rw [seeded_high s cap _ (L.ram_registers i)]
    let j := i%2^g
    have jb : j<B := (Nat.mod_lt _ (by positivity)).trans small
    have val := rep.arrs "guest" (by decide) j (by rw [empty,List.length_replicate]; exact jb)
    change s.mem (layout.arrAddr "guest" j)=0
    rw [val,empty,List.getD_eq_getElem?_getD]; simp [List.getElem?_replicate,jb]
  · intro i
    rw [seeded_high s cap _ (L.rom_registers i)]
    let j := i%2^g
    have jb : j<B := (Nat.mod_lt _ (by positivity)).trans small
    have blen : (e.arrs "buffer").length=B := by rw [buffer.2.2,List.length_append,List.length_replicate]; have := buffer.2.1; omega
    have val := rep.arrs "buffer" (by decide) j (by rwa [blen])
    change s.mem (layout.arrAddr "buffer" j)=xs[j]?.getD 0%2^g
    rw [val,buffer.2.2,pad_get]
    cases he : xs[j]? with
    | none => simp
    | some v => simpa using (Nat.mod_eq_of_lt (vals v (List.mem_of_getElem? he))).symm
  · intro i; exact Nat.two_pow_pos g

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private abbrev Exec := Lax808846Proofs.Reasoning.Run

/-- The field writer touches its two counters, the buffer length and the
buffer itself. In particular the current adjacency pointer is preserved. -/
structure FieldFrame (s t : Env) : Prop where
  vars : ∀ k, k≠"bits" → k≠"remaining" → k≠"len" → t.vars k=s.vars k
  arrays : ∀ a, a≠"buffer" → t.arrs a=s.arrs a
  tape : t.inp=s.inp
  output : t.out=s.out

theorem FieldFrame.refl (s : Env) : FieldFrame s s := ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩

theorem FieldFrame.trans {a b c : Env} (h : FieldFrame a b) (h' : FieldFrame b c) : FieldFrame a c :=
  ⟨fun k x y z => (h'.vars k x y z).trans (h.vars k x y z),fun k x => (h'.arrays k x).trans (h.arrays k x),
    h'.tape.trans h.tape,h'.output.trans h.output⟩

private theorem frame_set (s : Env) (key : String) (v : ℕ) (key_ok : key="bits" ∨ key="remaining") :
    FieldFrame s (s.setVar key v) := by
  refine ⟨?_,fun _ _ => rfl,rfl,rfl⟩
  intro k h₁ h₂ _
  rcases key_ok with rfl|rfl <;> simp [Env.setVar,h₁,h₂]

private theorem frame_write (s : Env) (v : ℕ) : FieldFrame s (appendCell s v) := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro k _ _ hk; simp [appendCell,Env.setVar,Env.setArr,hk]
  · intro a ha; simp [appendCell,Env.setVar,Env.setArr,ha]

theorem Buffer.setVar {capacity : ℕ} {xs : List ℕ} {s : Env} (buf : Buffer capacity xs s)
    (key : String) (v : ℕ) (different : key≠"len") : Buffer capacity xs (s.setVar key v) :=
  ⟨by simpa [Env.setVar,Ne.symm different] using buf.1,buf.2⟩

private def bitGuard : Cond := .lt (.lit 0) (.var "remaining")
private def bitBody : Com := seqs [
  emit (.and (.var "bits") (.lit 1)),.assign "bits" (.div (.var "bits") (.lit 2)),dec "remaining"]

private theorem readVar {s : Env} {B v : ℕ} {key : String} (eq : s.vars key=v) (fit : v < B) :
    (Lax808846Proofs.Imp.Expr.var key).evalB B s=some v := by
  simpa only [eq] using evalB_var (σ := s) (x := key) (by rwa [eq] : s.vars key < B)

private theorem bit_step {s : Env} {B n x d : ℕ} {xs : List ℕ}
    (buf : Buffer n xs s) (inside : xs.length < n) (nextLen : xs.length+1 < B) (hB : 2 < B)
    (vx : s.vars "bits"=x) (vd : s.vars "remaining"=d+1) (xb : x < B) (db : d+1 < B) :
    ∃ t, Exec B bitBody s t 19 ∧ Buffer n (xs++[Nat.land x 1]) t ∧ FieldFrame s t ∧
      t.vars "bits"=x/2 ∧ t.vars "remaining"=d := by
  let digit := Nat.land x 1
  let a := appendCell s digit
  let b := a.setVar "bits" (x/2)
  let t := b.setVar "remaining" d
  have low : digit=x%2 := Nat.and_two_pow_sub_one_eq_mod x 1
  have band := evalB_bin (op := .and) (readVar vx xb) (evalB_lit (by omega : 1 < B))
    (show digit < B by rw [low]; omega)
  have output := emit_run B n s xs _ digit buf inside nextLen band
  have va : a.vars "bits"=x := by simpa [a,appendCell,Env.setVar,Env.setArr] using vx
  have vb : b.vars "remaining"=d+1 := by simpa [b,a,appendCell,Env.setVar,Env.setArr] using vd
  have half := Lax808846Proofs.Reasoning.Run.assign (x := "bits")
    (evalB_bin (op := .div) (readVar va xb) (evalB_lit hB) (show x/2 < B from (Nat.div_le_self _ _).trans_lt xb))
  have decrease := Lax808846Proofs.Reasoning.Run.assign (x := "remaining")
    (evalB_bin (op := .sub) (readVar vb db) (evalB_lit (by omega : 1 < B)) (by change d+1-1 < B; omega))
  have run := output.seq (half.seq (decrease.seq Lax808846Proofs.Reasoning.Run.skip))
  refine ⟨t,?_,((buf.push digit inside).setVar _ _ (by decide : "bits"≠"len")).setVar _ _ (by decide : "remaining"≠"len"),
    ((frame_write s digit).trans (frame_set a _ _ (Or.inl rfl))).trans (frame_set b _ _ (Or.inr rfl)),?_,?_⟩
  · simpa only [Bop.apply_sub,Nat.add_sub_cancel,Lax808846Proofs.Imp.Expr.size,bitBody,seqs,dec,t,a,b] using run
  · simp [t,b,Env.setVar]
  · simp [t,Env.setVar]

private theorem field_loop (d : ℕ) {s : Env} {B n x : ℕ} {xs : List ℕ}
    (buf : Buffer n xs s) (room : xs.length+d ≤ n) (below : xs.length+d < B) (hB : 2 < B)
    (vx : s.vars "bits"=x) (vd : s.vars "remaining"=d) (xb : x < B) (db : d < B) :
    ∃ t, Exec B (.while bitGuard bitBody) s t (23*d+4) ∧ Buffer n (xs++binaryDigits d x) t ∧ FieldFrame s t := by
  have guard := evalB_condLt (evalB_lit (σ := s) (by omega : 0 < B)) (readVar vd db)
  induction d generalizing s xs x with
  | zero =>
    have stop := Lax808846Proofs.Reasoning.Run.while_false (c := bitBody)
      (show bitGuard.evalB B s=some false by simpa [bitGuard] using guard)
    exact ⟨s,stop,by simpa [binaryDigits] using buf,FieldFrame.refl _⟩
  | succ d ih =>
    have yes : bitGuard.evalB B s=some true := by simpa [bitGuard] using guard
    obtain ⟨t,step,bout,frame,tx,td⟩ := bit_step buf (by omega) (by omega) hB vx vd xb db
    have hroom : (xs++[Nat.land x 1]).length+d ≤ n := by simp; omega
    have hbelow : (xs++[Nat.land x 1]).length+d < B := by simp; omega
    obtain ⟨u,rest,final,frame'⟩ := ih bout hroom hbelow tx td ((Nat.div_le_self _ _).trans_lt xb) (by omega)
      (evalB_condLt (evalB_lit (σ := t) (by omega : 0 < B)) (readVar td (by omega)))
    have loop := OutputRAM.while_step yes step rest
    refine ⟨u,?_,by simpa [binaryDigits,List.append_assoc] using final,frame.trans frame'⟩
    exact loop.mono (by change 1+3+19+(23*d+4) ≤ 23*(d+1)+4; omega)

theorem field_run (B n d x : ℕ) (s : Env) (xs : List ℕ) (arg : E)
    (value : arg.evalB B s=some x) (buf : Buffer n xs s) (width : s.vars "width"=d)
    (room : xs.length+d+1 ≤ n) (below : xs.length+d+1 < B) (hB : 2 < B) :
    ∃ t, Exec B (field arg) s t (arg.size+23*d+16) ∧
      Buffer n (xs++wordCode (fieldWord (labelOf d x))) t ∧ FieldFrame s t := by
  let a := s.setVar "bits" x
  let b := a.setVar "remaining" d
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "bits") value
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "remaining") (readVar (s := a) (key := "width")
    (by simpa [a,Env.setVar] using width) (by omega : d < B))
  have buffer := (buf.setVar "bits" x (by decide)).setVar "remaining" d (by decide)
  obtain ⟨t,loop,bt,fr⟩ := field_loop d (s := b) (x := x) buffer (by omega) (by omega) hB
    (by simp [a,b,Env.setVar]) (by simp [b,Env.setVar]) (Lax808846Proofs.Imp.Expr.lt_of_evalB value) (by omega)
  let ys := xs++binaryDigits d x
  have len : ys.length=xs.length+d := by simp [ys,binaryDigits_length]
  have last := emit_run B n t ys (.lit 2) 2 bt (by omega) (by omega) (evalB_lit hB)
  have all := first.seq (second.seq (loop.seq (last.seq Lax808846Proofs.Reasoning.Run.skip)))
  have keep := (((frame_set s "bits" x (Or.inl rfl)).trans (frame_set a "remaining" d (Or.inr rfl))).trans fr).trans
    (frame_write t 2)
  refine ⟨appendCell t 2,all.mono (by change 1+arg.size+(2+(23*d+4+(8+1))) ≤ _; omega),?_,keep⟩
  simpa only [field_code,List.append_assoc] using bt.push 2 (by rw [List.length_append,binaryDigits_length]; omega)

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Buckets

open EndpointRanks

def ends (es : List Arc) := es.flatMap (fun e => [e.1,e.2])

def oriented (f : ℕ → ℕ) (es : List Arc) := es.flatMap (fun e => [(f e.1,f e.2),(f e.2,f e.1)])

theorem stable_number (d : EndpointRanks) (rest : List ℕ) (v : ℕ) (present : d.table v≠0) :
    (number d rest).table v=d.table v := by
  induction rest generalizing d with
  | nil => rfl
  | cons x rest ih =>
    have eq := insert_stable present x
    exact (ih (d.insert x) (eq ▸ present)).trans eq

/-- Labels are emitted as soon as an edge is read. An endpoint can never
change its label during later insertions. -/
def stream : EndpointRanks → List Arc → EndpointRanks × List Arc
  | d,[] => (d,[])
  | d,(u,v)::es =>
    let d₁ := d.insert u
    let d₂ := d₁.insert v
    let rest := stream d₂ es
    let a := d₁.table u
    let b := d₂.table v
    (rest.1,(a,b)::(b,a)::rest.2)

theorem stream_spec (d : EndpointRanks) (es : List Arc) :
    (stream d es).1 = number d (ends es) ∧ (stream d es).2=oriented (stream d es).1.table es := by
  induction es generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    let a := d.insert u
    let b := a.insert v
    obtain ⟨finished,hrest⟩ := ih b
    have hu : a.table u≠0 := (insert_present ..).mpr (Or.inl rfl)
    have huv : b.table u=a.table u := insert_stable hu v
    have hv : b.table v≠0 := (insert_present ..).mpr (Or.inl rfl)
    have lu : (stream b es).1.table u=a.table u := by
      rw [finished,stable_number b _ _ (huv ▸ hu),huv]
    have lv : (stream b es).1.table v=b.table v := by rw [finished,stable_number b _ _ hv]
    refine ⟨finished,?_⟩
    change (a.table u,b.table v)::(b.table v,a.table u)::(stream b es).2=
      ((stream b es).1.table u,(stream b es).1.table v)::((stream b es).1.table v,(stream b es).1.table u)::
        oriented (stream b es).1.table es
    rw [lu,lv,hrest]

def inputPairs (g : InputGraph) := g.edges.map (fun e => (e.1.val,e.2.val))

theorem input_ends (g : InputGraph) : ends (inputPairs g)=EndpointRanks.endpoints g := by
  simp [ends,inputPairs,EndpointRanks.endpoints,List.flatMap_map,Function.comp_def]

theorem streaming_ranks (g : InputGraph) :
    (stream empty (inputPairs g)).1=rankTable g ∧ (stream empty (inputPairs g)).2=rankedArcs g := by
  obtain ⟨first,second⟩ := stream_spec empty (inputPairs g)
  rw [input_ends] at first
  refine ⟨first,?_⟩
  rw [second,first]
  simp [oriented,inputPairs,rankedArcs,rename,arcs,rank,List.flatMap_map,List.map_flatMap,Function.comp_def,rankTable]

/-- An extra column records the source of the directed edge allocated at
each positive address. It allows sequential printing of the edge section. -/
structure Tables where
  heap : Heap
  origin : ℕ → ℕ

def Tables.empty : Tables := ⟨Heap.empty,fun _ => 0⟩
def Tables.push (s : Tables) (e : Arc) : Tables :=
  ⟨s.heap.push e,Function.update s.origin (s.heap.size+1) e.1⟩

structure Stored (s : Tables) (es : List Arc) : Prop where
  chains : Represents s.heap es
  lookup : ∀ i e, es[i]?=some e → (s.origin (i+1),s.heap.dest (i+1))=e

theorem stored_empty : Stored Tables.empty [] := ⟨empty_represents,by simp⟩

theorem Stored.push {s : Tables} {es : List Arc} (st : Stored s es) (e : Arc) :
    Stored (s.push e) (es++[e]) := by
  refine ⟨st.chains.push e,?_⟩
  intro i a hit
  by_cases old : i < es.length
  · rw [List.getElem?_append_left old] at hit
    have ne : i+1≠s.heap.size+1 := by have := st.chains.1; omega
    simpa [Tables.push,Heap.push,Function.update_of_ne ne] using st.lookup i a hit
  · rw [List.getElem?_append_right (by omega)] at hit
    have lim := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [List.length_singleton] at lim
    have idx : i=es.length := by omega
    have ab : e=a := by simpa only [idx,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] using hit
    subst a
    simp [idx,Tables.push,Heap.push,st.chains.1]

theorem store_arcs (s : Tables) (pre es : List Arc) (st : Stored s pre) :
    Stored (es.foldl Tables.push s) (pre++es) := by
  induction es generalizing s pre with
  | nil => simpa using st
  | cons e es ih => simpa [List.append_assoc] using ih (s.push e) (pre++[e]) (st.push e)

end BackreferenceMatching.Triangle.Buckets
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

abbrev NativeRun := Lax808846Proofs.Reasoning.Run

def fieldKeys : List String := ["bits","remaining","len"]
def pointerKeys := "ptr"::fieldKeys
def rowKeys := "row"::pointerKeys

structure Preserved (keys : List String) (s t : Env) : Prop where
  vars : ∀ k, k∉keys → t.vars k=s.vars k
  arrays : ∀ a, a≠"buffer" → t.arrs a=s.arrs a
  tape : t.inp=s.inp
  output : t.out=s.out

theorem Preserved.refl (keys : List String) (s : Env) : Preserved keys s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩

theorem Preserved.trans {ks : List String} {s t u : Env} (h : Preserved ks s t) (h' : Preserved ks t u) :
    Preserved ks s u :=
  ⟨fun k hk => (h'.vars k hk).trans (h.vars k hk),fun k hk => (h'.arrays k hk).trans (h.arrays k hk),
    h'.tape.trans h.tape,h'.output.trans h.output⟩

theorem Preserved.more {ks : List String} {s t : Env} (h : Preserved ks s t) (key : String) : Preserved (key::ks) s t :=
  ⟨fun k hk => h.vars k (fun m => hk (.tail _ m)),h.arrays,h.tape,h.output⟩

theorem Preserved.assign {ks : List String} (s : Env) (key : String) (v : ℕ) (mem : key∈ks) :
    Preserved ks s (s.setVar key v) := by
  refine ⟨?_,fun _ _ => rfl,rfl,rfl⟩
  intro k other
  have ne : k≠key := fun h => other (h ▸ mem)
  simp [Env.setVar,ne]

theorem FieldFrame.preserves {s t : Env} (f : FieldFrame s t) : Preserved fieldKeys s t := by
  refine ⟨?_,f.arrays,f.tape,f.output⟩
  intro k hk
  simp [fieldKeys] at hk
  exact f.vars k hk.1 hk.2.1 hk.2.2

theorem append_preserved (s : Env) (v : ℕ) : Preserved fieldKeys s (appendCell s v) := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro k hk
    have diff : k≠"len" := fun h => hk (by simp [fieldKeys,h])
    simp [appendCell,Env.setVar,Env.setArr,diff]
  · intro a ha; simp [appendCell,Env.setVar,Env.setArr,ha]

structure TableArrays (B : ℕ) (T : Tables) (s : Env) : Prop where
  heads : ∀ i, i < B → (s.arrs "head")[i]?=some (T.heap.head i)
  links : ∀ i, i < B → (s.arrs "link")[i]?=some (T.heap.link i)
  dest : ∀ i, i < B → (s.arrs "dest")[i]?=some (T.heap.dest i)
  origin : ∀ i, i < B → (s.arrs "source")[i]?=some (T.origin i)

theorem TableArrays.keep {B : ℕ} {T : Tables} {s t : Env} {ks : List String}
    (h : TableArrays B T s) (fr : Preserved ks s t) : TableArrays B T t := by
  constructor
  · intro i hi; rw [fr.arrays "head" (by decide)]; exact h.heads i hi
  · intro i hi; rw [fr.arrays "link" (by decide)]; exact h.links i hi
  · intro i hi; rw [fr.arrays "dest" (by decide)]; exact h.dest i hi
  · intro i hi; rw [fr.arrays "source" (by decide)]; exact h.origin i hi

theorem var_read {B v : ℕ} {s : Env} {key : String} (eq : s.vars key=v) (h : v < B) :
    (Lax808846Proofs.Imp.Expr.var key).evalB B s=some v := by
  simpa only [eq] using evalB_var (σ := s) (x := key) (by rwa [eq] : s.vars key < B)

def fields (d : ℕ) (vs : List ℕ) := vs.flatMap (fun v => wordCode (fieldWord (labelOf d v)))

@[simp] theorem fields_nil (d : ℕ) : fields d []=[] := rfl
@[simp] theorem fields_cons (d v : ℕ) (vs : List ℕ) :
    fields d (v::vs)=wordCode (fieldWord (labelOf d v))++fields d vs := rfl

@[simp] theorem encoded_field_len (d v : ℕ) : (wordCode (fieldWord (labelOf d v))).length=d+1 := by
  rw [field_code]; simp [binaryDigits_length]

@[simp] theorem fields_len (d : ℕ) (vs : List ℕ) : (fields d vs).length=vs.length*(d+1) := by
  induction vs with
  | nil => simp
  | cons a vs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem chain_bound {T : Heap} {p : ℕ} {vs : List ℕ} (c : Chain T p vs) : p ≤ T.size := by
  cases c with
  | nil => omega
  | cons _ h _ => exact h

def pointerTest : Cond := .lt (.lit 0) (.var "ptr")
def pointerStep : Com := seqs [field (.get "dest" (.var "ptr")),.assign "ptr" (.get "link" (.var "ptr"))]

/-- The loop follows each link once, emitting the fixed-width name at that
edge. Its time is proportional to the total size of this one adjacency row. -/
theorem follow_row (B n d : ℕ) (T : Tables) {p : ℕ} {vs : List ℕ} (chain : Chain T.heap p vs)
    (s : Env) (xs : List ℕ) (buf : Buffer n xs s) (arrays : TableArrays B T s)
    (ptr : s.vars "ptr"=p) (width : s.vars "width"=d) (hB : 2 < B) (size : T.heap.size < B)
    (labels : ∀ v∈vs, v < B) (room : xs.length+(fields d vs).length ≤ n)
    (below : xs.length+(fields d vs).length < B) :
    ∃ t, NativeRun B (.while pointerTest pointerStep) s t ((23*d+26)*vs.length+4) ∧
      Buffer n (xs++fields d vs) t ∧ Preserved pointerKeys s t := by
  induction chain generalizing s xs with
  | nil =>
    have test := evalB_condLt (evalB_lit (σ := s) (by omega : 0 < B)) (var_read ptr (by omega : 0 < B))
    have stop := Lax808846Proofs.Reasoning.Run.while_false (c := pointerStep)
      (show pointerTest.evalB B s=some false by simpa [pointerTest] using test)
    exact ⟨s,stop,by simpa using buf,Preserved.refl ..⟩
  | @cons p vs positive fit tail ih =>
    have pv := var_read ptr (fit.trans_lt size)
    have test := evalB_condLt (evalB_lit (σ := s) (by omega : 0 < B)) pv
    have yes : pointerTest.evalB B s=some true := by simpa [pointerTest,positive] using test
    have ge := evalB_get pv (arrays.dest p (fit.trans_lt size)) (labels _ (.head _))
    have hLen : (fields d (T.heap.dest p::vs)).length=d+1+(fields d vs).length := by
      rw [fields_cons,List.length_append,encoded_field_len]
    rw [hLen] at room below
    obtain ⟨a,inside,buffer,frame⟩ := field_run B n d _ s xs _ ge buf width (by omega) (by omega) hB
    have pa := (frame.vars "ptr" (by decide) (by decide) (by decide)).trans ptr
    have ar := arrays.keep frame.preserves
    have link := evalB_get (var_read pa (fit.trans_lt size)) (ar.links p (fit.trans_lt size))
      ((chain_bound tail).trans_lt size)
    let b := a.setVar "ptr" (T.heap.link p)
    have go := Lax808846Proofs.Reasoning.Run.assign (x := "ptr") link
    have body : NativeRun B pointerStep s b (23*d+22) := (inside.seq (go.seq Lax808846Proofs.Reasoning.Run.skip)).mono
      (by change 2+23*d+16+(3+1) ≤ 23*d+22; omega)
    have keep := (frame.preserves.more "ptr").trans (Preserved.assign a "ptr" (T.heap.link p) (.head _))
    have wNext : b.vars "width"=d := (keep.vars "width" (by decide)).trans width
    let ys := xs++wordCode (fieldWord (labelOf d (T.heap.dest p)))
    have yLen : ys.length=xs.length+(d+1) := by simp [ys]
    obtain ⟨z,rest,bout,fr⟩ := ih b ys (buffer.setVar _ _ (by decide)) (arrays.keep keep)
      (by simp [b,Env.setVar]) wNext (fun v hv => labels v (.tail _ hv))
      (by omega) (by omega)
    have loop := OutputRAM.while_step yes body rest
    refine ⟨z,loop.mono ?_,by simpa only [ys,fields_cons,List.append_assoc] using bout,keep.trans fr⟩
    change 1+3+(23*d+22)+((23*d+26)*vs.length+4) ≤ (23*d+26)*(vs.length+1)+4
    rw [Nat.mul_add]
    omega

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Contents of one bounded direct-address array. The equality also fixes
its physical length, including the zero cells beyond the stored keys. -/
def Column (B : ℕ) (s : Env) (name : String) (f : ℕ → ℕ) :=
  s.arrs name=arrOf B f

theorem Column.get {B : ℕ} {s : Env} {name : String} {f : ℕ → ℕ} (h : Column B s name f)
    {i : ℕ} (hi : i<B) : (s.arrs name)[i]?=some (f i) := by rw [h,getElem?_arrOf _ hi]

theorem Column.length {B : ℕ} {s : Env} {name : String} {f : ℕ → ℕ} (h : Column B s name f) :
    (s.arrs name).length=B := by rw [h,length_arrOf]

theorem Column.update {B : ℕ} {s : Env} {name : String} {f : ℕ → ℕ} (h : Column B s name f)
    (i v : ℕ) : Column B (s.setArr name i v) name (Function.update f i v) := by
  unfold Column at h ⊢
  rw [arrs_setArr,if_pos rfl,h,set_arrOf]
  apply arrOf_congr; intro j _
  by_cases eq : j=i <;> simp [eq,Function.update_of_ne]

structure RanksIn (B : ℕ) (d : EndpointRanks) (s : Env) : Prop where
  count : s.vars "rankCount"=d.count
  column : Column B s "rank" d.table

def insertEnv (s : Env) (d : EndpointRanks) (x : ℕ) : Env :=
  if d.table x=0 then (s.setVar "rankCount" (d.count+1)).setArr "rank" x (d.count+1) else s

def internEnv (s : Env) (d : EndpointRanks) (x : ℕ) (out : String) :=
  (insertEnv s d x).setVar out ((d.insert x).table x)

theorem intern_spec {B : ℕ} (s : Env) (d : EndpointRanks) (x : ℕ) (key out : String)
    (h : RanksIn B d s) (ok : EndpointRanks.WellFormed d) (pos : s.vars key=x)
    (distinct : key≠"rankCount") (outKey : out≠"rankCount") (fit : x < B) (room : d.count+1<B) :
    NativeRun B (intern key out) s (internEnv s d x out) 17 ∧ RanksIn B (d.insert x) (internEnv s d x out) := by
  let cond : Cond := .eq (.get "rank" (.var key)) (.lit 0)
  let body := seqs [inc "rankCount",.store "rank" (.var key) (.var "rankCount")]
  let t := insertEnv s d x
  have eq := evalB_condEq (evalB_get (var_read pos fit) (h.column.get fit) ((ok.1 x).trans_lt (by omega)))
    (evalB_lit (by omega : 0<B))
  have phase : NativeRun B (.ite cond body .skip) s t 13 ∧ RanksIn B (d.insert x) t := by
    by_cases fresh : d.table x=0
    · let v := s.setVar "rankCount" (d.count+1)
      have assign := Lax808846Proofs.Reasoning.Run.assign (x := "rankCount") (evalB_bin (op := .add)
        (var_read h.count (by omega : d.count<B)) (evalB_lit (by omega : 1<B)) room)
      have keyAt : v.vars key=x := by simpa [v,distinct] using pos
      have countAt : v.vars "rankCount"=d.count+1 := by simp [v]
      have store := Lax808846Proofs.Reasoning.Run.store (a := "rank") (var_read keyAt fit) (var_read countAt room)
        (show x<(v.arrs "rank").length by change x<(s.arrs "rank").length; rwa [h.column.length])
      have yes : cond.evalB B s=some true := by simpa [cond,fresh] using eq
      have run := Lax808846Proofs.Reasoning.Run.ite_true (d := .skip) yes (assign.seq (store.seq Lax808846Proofs.Reasoning.Run.skip))
      have endAt : t=v.setArr "rank" x (d.count+1) := by simp [t,insertEnv,fresh,v]
      rw [endAt]
      refine ⟨run.mono (by change 13≤13; decide),?_,?_⟩
      · simp [EndpointRanks.insert,fresh,v]
      · have col : Column B v "rank" d.table := h.column
        simpa [EndpointRanks.insert,fresh] using col.update x (d.count+1)
    · have no : cond.evalB B s=some false := by simpa [cond,fresh] using eq
      simpa [t,insertEnv,EndpointRanks.insert,fresh] using
        And.intro ((Lax808846Proofs.Reasoning.Run.ite_false (c := body) no Lax808846Proofs.Reasoning.Run.skip).mono
          (by change 1+4+1≤13; decide)) h
  have keyAt : t.vars key=x := by by_cases fresh : d.table x=0 <;> simpa [t,insertEnv,fresh,distinct] using pos
  have val := evalB_get (var_read keyAt fit) (phase.2.column.get fit)
    (((EndpointRanks.insert_ok ok x).1 x).trans_lt ((EndpointRanks.insert_count d x).trans_lt room))
  have last := Lax808846Proofs.Reasoning.Run.assign (x := out) val
  refine ⟨phase.1.seq (last.seq Lax808846Proofs.Reasoning.Run.skip),?_,phase.2.column⟩
  simpa [internEnv,Ne.symm outKey] using phase.2.count

theorem intern_vars (s : Env) (d : EndpointRanks) (x : ℕ) (out k : String)
    (ne : k≠out) (cnt : k≠"rankCount") : (internEnv s d x out).vars k=s.vars k := by
  by_cases fresh : d.table x=0 <;> simp [internEnv,insertEnv,ne,cnt,fresh]

theorem intern_other (s : Env) (d : EndpointRanks) (x : ℕ) (out k : String) (ne : k≠"rank") :
    (internEnv s d x out).arrs k=s.arrs k := by
  by_cases fresh : d.table x=0 <;> simp [internEnv,insertEnv,ne,fresh]

@[simp] theorem intern_inp (s : Env) (d : EndpointRanks) (x : ℕ) (out : String) :
    (internEnv s d x out).inp=s.inp := by
  by_cases fresh : d.table x=0 <;> simp [internEnv,insertEnv,fresh]

@[simp] theorem intern_out (s : Env) (d : EndpointRanks) (x : ℕ) (out : String) :
    (internEnv s d x out).out=s.out := by
  by_cases fresh : d.table x=0 <;> simp [internEnv,insertEnv,fresh]

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

structure EdgesIn (B : ℕ) (T : Tables) (s : Env) : Prop where
  nodes : s.vars "nodes"=T.heap.size
  heads : Column B s "head" T.heap.head
  links : Column B s "link" T.heap.link
  dest : Column B s "dest" T.heap.dest
  origin : Column B s "source" T.origin

theorem EdgesIn.read {B : ℕ} {T : Tables} {s : Env} (h : EdgesIn B T s) : TableArrays B T s :=
  ⟨fun _ => h.heads.get,fun _ => h.links.get,fun _ => h.dest.get,fun _ => h.origin.get⟩

def pushedEnv (s : Env) (T : Tables) (e : Arc) :=
  let j := T.heap.size+1
  ((((s.setVar "nodes" j).setArr "source" j e.1).setArr "dest" j e.2).setArr "link" j (T.heap.head e.1)).setArr "head" e.1 j

theorem push_spec {B : ℕ} (s : Env) (T : Tables) (x y : String) (e : Arc)
    (state : EdgesIn B T s) (sx : s.vars x=e.1) (sy : s.vars y=e.2)
    (xn : x≠"nodes") (yn : y≠"nodes") (ax : e.1<B) (ay : e.2<B)
    (room : T.heap.size+1<B) (headFit : T.heap.head e.1<B) :
    NativeRun B (pushArc x y) s (pushedEnv s T e) 18 ∧ EdgesIn B (T.push e) (pushedEnv s T e) := by
  let j := T.heap.size+1
  let a := s.setVar "nodes" j
  let b := a.setArr "source" j e.1
  let c := b.setArr "dest" j e.2
  let d := c.setArr "link" j (T.heap.head e.1)
  have step := Lax808846Proofs.Reasoning.Run.assign (x := "nodes") (evalB_bin (op := .add)
    (var_read state.nodes (by omega : T.heap.size<B)) (evalB_lit (by omega : 1<B)) room)
  have ap : a.vars "nodes"=j := by simp [a]
  have xv : a.vars x=e.1 := by simpa [a,xn] using sx
  have yv : a.vars y=e.2 := by simpa [a,yn] using sy
  have save1 := Lax808846Proofs.Reasoning.Run.store (a := "source") (var_read ap room) (var_read xv ax)
    (by change j<(s.arrs "source").length; rwa [state.origin.length])
  have bc : Column B b "dest" T.heap.dest := by simpa [Column,b,a] using state.dest
  have save2 := Lax808846Proofs.Reasoning.Run.store (a := "dest") (var_read (s := b) (key := "nodes") (v := j) ap room) (var_read (s := b) (key := y) (v := e.2) yv ay)
    (by rw [bc.length]; exact room)
  have cc : Column B c "link" T.heap.link := by simpa [Column,c,b,a] using state.links
  have ch : Column B c "head" T.heap.head := by simpa [Column,c,b,a] using state.heads
  have vhead := evalB_get (var_read (s := c) (key := x) (v := e.1) xv ax) (ch.get ax) headFit
  have save3 := Lax808846Proofs.Reasoning.Run.store (a := "link") (var_read (s := c) (key := "nodes") (v := j) ap room) vhead
    (by rw [cc.length]; exact room)
  have dh : Column B d "head" T.heap.head := by simpa [Column,d] using ch
  have save4 := Lax808846Proofs.Reasoning.Run.store (a := "head") (var_read (s := d) (key := x) (v := e.1) xv ax) (var_read (s := d) (key := "nodes") (v := j) ap room)
    (by rw [dh.length]; exact ax)
  have run := step.seq (save1.seq (save2.seq (save3.seq (save4.seq Lax808846Proofs.Reasoning.Run.skip))))
  refine ⟨run,ap,dh.update e.1 j,?_,?_,?_⟩
  · have hh := cc.update j (T.heap.head e.1)
    simpa [Column,pushedEnv,Tables.push,Heap.push,d,c,b,a,j] using hh
  · have hh := bc.update j e.2
    simpa [Column,pushedEnv,Tables.push,Heap.push,d,c,b,a,j] using hh
  · have ac : Column B a "source" T.origin := state.origin
    have hh := ac.update j e.1
    simpa [Column,pushedEnv,Tables.push,Heap.push,d,c,b,a,j] using hh

@[simp] theorem pushed_inp (s : Env) (T : Tables) (e : Arc) : (pushedEnv s T e).inp=s.inp := rfl
@[simp] theorem pushed_out (s : Env) (T : Tables) (e : Arc) : (pushedEnv s T e).out=s.out := rfl

theorem pushed_vars (s : Env) (T : Tables) (e : Arc) (key : String) (ne : key≠"nodes") :
    (pushedEnv s T e).vars key=s.vars key := by simp [pushedEnv,ne]

theorem pushed_arrays (s : Env) (T : Tables) (e : Arc) (key : String)
    (h : key≠"head") (l : key≠"link") (o : key≠"source") (d : key≠"dest") :
    (pushedEnv s T e).arrs key=s.arrs key := by simp [pushedEnv,h,l,o,d]

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

structure Reserved (s t : Env) : Prop where
  row : t.vars "row"=s.vars "row"
  len : t.vars "len"=s.vars "len"
  buffer : t.arrs "buffer"=s.arrs "buffer"
  guest : t.arrs "guest"=s.arrs "guest"
  out : t.out=s.out

theorem Reserved.refl (s : Env) : Reserved s s := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem Reserved.trans {s t u : Env} (h : Reserved s t) (j : Reserved t u) : Reserved s u :=
  ⟨j.row.trans h.row,j.len.trans h.len,j.buffer.trans h.buffer,j.guest.trans h.guest,j.out.trans h.out⟩

theorem Reserved.intern (s : Env) (d : EndpointRanks) (x : ℕ) (out : String) (r : "row"≠out) (l : "len"≠out) :
    Reserved s (internEnv s d x out) := ⟨intern_vars _ _ _ _ _ r (by decide),intern_vars _ _ _ _ _ l (by decide),
    intern_other _ _ _ _ _ (by decide),intern_other _ _ _ _ _ (by decide),intern_out ..⟩

theorem Reserved.push (s : Env) (T : Tables) (e : Arc) : Reserved s (pushedEnv s T e) :=
  ⟨pushed_vars _ _ _ _ (by decide),pushed_vars _ _ _ _ (by decide),pushed_arrays _ _ _ _ (by decide) (by decide) (by decide) (by decide),
    pushed_arrays _ _ _ _ (by decide) (by decide) (by decide) (by decide),rfl⟩

theorem EdgesIn.intern {B : ℕ} {T : Tables} {s : Env} (st : EdgesIn B T s)
    (d : EndpointRanks) (x : ℕ) (out : String) (o : "nodes"≠out) : EdgesIn B T (internEnv s d x out) := by
  refine ⟨(intern_vars _ _ _ _ _ o (by decide)).trans st.nodes,?_,?_,?_,?_⟩
  all_goals unfold Column; rw [intern_other _ _ _ _ _ (by decide)]
  exacts [st.heads,st.links,st.dest,st.origin]

theorem RanksIn.push {B : ℕ} {s : Env} {d : EndpointRanks} (st : RanksIn B d s)
    (T : Tables) (e : Arc) : RanksIn B d (pushedEnv s T e) := by
  refine ⟨(pushed_vars _ _ _ _ (by decide)).trans st.count,?_⟩
  unfold Column; rw [pushed_arrays _ _ _ _ (by decide) (by decide) (by decide) (by decide)]; exact st.column

def pairForward (d : EndpointRanks) (e : Arc) : Arc :=
  let d' := d.insert e.1
  (d'.table e.1,(d'.insert e.2).table e.2)

theorem load_edge (B : ℕ) (s : Env) (d : EndpointRanks) (T : Tables) (e : Arc) (old : List Arc) (l : ℕ) (rest : List ℕ)
    (ranks : RanksIn B d s) (edges : EdgesIn B T s) (ok : EndpointRanks.WellFormed d) (stored : Stored T old)
    (hin : s.inp=e.1::e.2::rest) (count : s.vars "edges"=l+1)
    (lc : l+1<B) (cap : d.count+2<B) (size : T.heap.size+2<B) (ux : e.1<B) (vx : e.2<B) :
    let d' := (d.insert e.1).insert e.2
    let a := pairForward d e
    let T' := (T.push a).push (a.2,a.1)
    ∃ t, NativeRun B loadEdge s t 77 ∧ RanksIn B d' t ∧ EdgesIn B T' t ∧
      t.inp=rest ∧ t.vars "edges"=l ∧ Reserved s t := by
  intro d' a T'
  let s₁ := {s.setVar "u" e.1 with inp := e.2::rest}
  let s₂ := {s₁.setVar "v" e.2 with inp := rest}
  let dx := d.insert e.1
  let t₁ := internEnv s₂ d e.1 "a"
  let t₂ := internEnv t₁ dx e.2 "b"
  let t₃ := pushedEnv t₂ T a
  let t₄ := pushedEnv t₃ (T.push a) (a.2,a.1)
  let t := t₄.setVar "edges" l
  have r1 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "u") hin
  have r2 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "v") (show s₁.inp=e.2::rest from rfl)
  have r0 : RanksIn B d s₂ := ⟨by simpa [s₂,s₁] using ranks.count,ranks.column⟩
  have e0 : EdgesIn B T s₂ := ⟨by simpa [s₂,s₁] using edges.nodes,edges.heads,edges.links,edges.dest,edges.origin⟩
  obtain ⟨i1,h1⟩ := intern_spec s₂ d e.1 "u" "a" r0 ok (by simp [s₂,s₁]) (by decide) (by decide) ux (by omega)
  have dxCount := EndpointRanks.insert_count d e.1
  have dxOk := EndpointRanks.insert_ok ok e.1
  obtain ⟨i2,h2⟩ := intern_spec t₁ dx e.2 "v" "b" h1 dxOk ((intern_vars _ _ _ _ _ (by decide : "v"≠"a") (by decide)).trans
    (show s₂.vars "v"=e.2 by simp [s₂])) (by decide) (by decide) vx (by dsimp [dx]; omega)
  have ha : t₂.vars "a"=a.1 := (intern_vars _ _ _ _ _ (by decide : "a"≠"b") (by decide)).trans
    (by simp [t₁,internEnv,a,pairForward])
  have hb : t₂.vars "b"=a.2 := by simp [t₂,internEnv,a,pairForward,dx]
  have xa : a.1<B := (dxOk.1 e.1).trans_lt (dxCount.trans_lt (by omega))
  have xb : a.2<B := ((EndpointRanks.insert_ok dxOk e.2).1 e.2).trans_lt
    ((EndpointRanks.insert_count dx e.2).trans_lt (by dsimp [dx]; omega))
  have e2 := (e0.intern d e.1 "a" (by decide)).intern dx e.2 "b" (by decide)
  have head1 := chain_bound (stored.chains.2 a.1)
  obtain ⟨p1,hp1⟩ := push_spec t₂ T "a" "b" a e2 ha hb (by decide) (by decide) xa xb (by omega) (by omega)
  have head2 := chain_bound ((stored.push a).chains.2 a.2)
  have grow : (T.push a).heap.size=T.heap.size+1 := rfl
  obtain ⟨p2,hp2⟩ := push_spec t₃ (T.push a) "b" "a" (a.2,a.1) hp1
    ((pushed_vars _ _ _ _ (by decide : "b"≠"nodes")).trans hb) ((pushed_vars _ _ _ _ (by decide : "a"≠"nodes")).trans ha)
    (by decide) (by decide) xb xa (by omega) (head2.trans_lt (by omega))
  have remain : t₄.vars "edges"=l+1 :=
    (pushed_vars _ _ _ _ (by decide)).trans ((pushed_vars _ _ _ _ (by decide)).trans
      ((intern_vars _ _ _ _ _ (by decide) (by decide)).trans ((intern_vars _ _ _ _ _ (by decide) (by decide)).trans
        (show s₂.vars "edges"=l+1 by simpa [s₂,s₁] using count))))
  have decRun := Lax808846Proofs.Reasoning.Run.assign (x := "edges") (evalB_bin (op := .sub)
    (var_read remain lc) (evalB_lit (by omega : 1<B)) (by change l+1-1<B; omega))
  have run := r1.seq (r2.seq (i1.seq (i2.seq (p1.seq (p2.seq (decRun.seq Lax808846Proofs.Reasoning.Run.skip))))))
  have ranks4 := (h2.push T a).push (T.push a) (a.2,a.1)
  have res : Reserved s s₂ := by constructor <;> simp [s₂,s₁]
  have res2 := (res.trans (Reserved.intern s₂ d e.1 "a" (by decide) (by decide))).trans
    (Reserved.intern t₁ dx e.2 "b" (by decide) (by decide))
  have res4 := (res2.trans (Reserved.push t₂ T a)).trans (Reserved.push t₃ (T.push a) (a.2,a.1))
  refine ⟨t,?_,⟨by simpa [t] using ranks4.count,ranks4.column⟩,
    ⟨by simpa [t] using hp2.nodes,hp2.heads,hp2.links,hp2.dest,hp2.origin⟩,?_,by simp [t],
    res4.trans (by constructor <;> simp [t,t₄])⟩
  · simpa only [loadEdge,seqs,dec,t,Bop.apply_sub,Nat.add_sub_cancel,Lax808846Proofs.Imp.Expr.size] using run
  · simp [t,t₄,t₃,t₂,t₁,s₂]

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def edgeGuard : Cond := .lt (.lit 0) (.var "edges")

theorem scan_edges (B : ℕ) (todo : List Arc) (d : EndpointRanks) (T : Tables) (old : List Arc)
    (s : Env) (rest : List ℕ) (ranks : RanksIn B d s) (edges : EdgesIn B T s)
    (ok : EndpointRanks.WellFormed d) (st : Stored T old) (hin : s.inp=ends todo++rest)
    (count : s.vars "edges"=todo.length) (bound : todo.length<B)
    (rankRoom : d.count+2*todo.length<B) (nodeRoom : T.heap.size+2*todo.length<B)
    (endFit : ∀ e∈todo, e.1<B ∧ e.2<B) :
    ∃ t, NativeRun B (.while edgeGuard loadEdge) s t (81*todo.length+4) ∧
      RanksIn B (stream d todo).1 t ∧ EdgesIn B ((stream d todo).2.foldl Tables.push T) t ∧
      t.inp=rest ∧ t.vars "edges"=0 ∧ Reserved s t := by
  have guard := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read count bound)
  induction todo generalizing d T old s with
  | nil =>
    have stop := Lax808846Proofs.Reasoning.Run.while_false (c := loadEdge)
      (show edgeGuard.evalB B s=some false by simpa [edgeGuard] using guard)
    exact ⟨s,stop,ranks,edges,by simpa [ends] using hin,count,Reserved.refl _⟩
  | cons e todo ih =>
    simp only [List.length_cons] at rankRoom nodeRoom bound
    let dx := d.insert e.1
    let dt := dx.insert e.2
    let a := pairForward d e
    let T' := (T.push a).push (a.2,a.1)
    have yes : edgeGuard.evalB B s=some true := by simpa [edgeGuard] using guard
    obtain ⟨t,step,rt,et,input,remaining,fr⟩ := load_edge B s d T e old todo.length (ends todo++rest)
      ranks edges ok st (by simpa [ends] using hin) count bound (by omega) (by omega)
      (endFit _ (.head _)).1 (endFit _ (.head _)).2
    have first := EndpointRanks.insert_count d e.1
    have second := EndpointRanks.insert_count dx e.2
    have dtRoom : dt.count+2*todo.length<B := by change (dx.insert e.2).count+_ < B; change dx.count≤d.count+1 at first; omega
    have tailRoom : T'.heap.size+2*todo.length<B := by change T.heap.size+1+1+_ < B; omega
    have stok := (st.push a).push (a.2,a.1)
    have dok := EndpointRanks.insert_ok (EndpointRanks.insert_ok ok e.1) e.2
    have later := ih dt T' _ t rt et dok stok input remaining (by omega) dtRoom tailRoom
      (fun e he => endFit e (.tail _ he))
    obtain ⟨z,tail,rz,ez,iz,cz,kz⟩ := later (evalB_condLt (evalB_lit (by omega : 0<B)) (var_read remaining (by omega)))
    refine ⟨z,(OutputRAM.while_step yes step tail).mono ?_,rz,ez,iz,cz,fr.trans kz⟩
    change 1+3+77+(81*todo.length+4)≤81*(todo.length+1)+4
    omega

def initialEnv (B : ℕ) (g : InputGraph) := initEnv (fun _ => B) g.code

def builtTables (g : InputGraph) := (rankedArcs g).foldl Tables.push Tables.empty

theorem built_stored (g : InputGraph) : Stored (builtTables g) (rankedArcs g) := by
  simpa only [builtTables,List.nil_append] using store_arcs Tables.empty [] (rankedArcs g) stored_empty

def readGraph := seqs [.read "vertices",.read "edges",.while edgeGuard loadEdge]

theorem read_graph (g : InputGraph) (B : ℕ) (vertices : g.vertices < B) (fit : 2*g.edges.length < B) :
    ∃ t, NativeRun B readGraph (initialEnv B g) t (81*g.edges.length+7) ∧
      EdgesIn B (builtTables g) t ∧ Buffer B [] t ∧ t.vars "row"=0 ∧
      t.arrs "guest"=List.replicate B 0 ∧ t.out=[] := by
  let s := initialEnv B g
  let t₁ := {s.setVar "vertices" g.vertices with inp := g.edges.length::EndpointRanks.endpoints g}
  let t₂ := {t₁.setVar "edges" g.edges.length with inp := EndpointRanks.endpoints g}
  have r1 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "vertices") (show s.inp=g.vertices::g.edges.length::EndpointRanks.endpoints g from rfl)
  have r2 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "edges") (show t₁.inp=g.edges.length::EndpointRanks.endpoints g from rfl)
  have rank : RanksIn B EndpointRanks.empty t₂ := ⟨rfl,replicate_eq_arrOf B 0⟩
  have ed : EdgesIn B Tables.empty t₂ := ⟨rfl,replicate_eq_arrOf B 0,replicate_eq_arrOf B 0,replicate_eq_arrOf B 0,replicate_eq_arrOf B 0⟩
  have endpoints : ∀ e∈inputPairs g, e.1<B ∧ e.2<B := by
    rintro _ h; obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
    exact ⟨u.isLt.trans vertices,v.isLt.trans vertices⟩
  have len : (inputPairs g).length=g.edges.length := by simp [inputPairs]
  obtain ⟨t,run,_,graph,_,_,reserve⟩ := scan_edges B (inputPairs g) EndpointRanks.empty Tables.empty [] t₂ [] rank ed
    EndpointRanks.empty_ok stored_empty (by simp [input_ends,t₂]) (by simpa [t₂] using len.symm) (by omega)
    (by dsimp [EndpointRanks.empty]; omega) (by dsimp [Tables.empty,Heap.empty]; omega) endpoints
  rw [(streaming_ranks g).2] at graph
  have r := r1.seq (r2.seq (run.seq Lax808846Proofs.Reasoning.Run.skip))
  exact ⟨t,r.mono (by rw [len]; omega),graph,⟨reserve.len,by simp,reserve.buffer⟩,reserve.row,reserve.guest,reserve.out⟩

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def rowWords (d : ℕ) (vs : List ℕ) := fields d vs++[3]

theorem field_rowWords (d : ℕ) (vs : List ℕ) :
    rowWords d vs=wordCode (rowWord (vs.map (labelOf d))) := by
  simp [rowWords,fields,rowWord,fieldsWord,wordCode,List.map_flatMap,List.flatMap_map,Function.comp_def]

private theorem close_row (B n : ℕ) (s : Env) (xs : List ℕ) (key : String) (i : ℕ)
    (buf : Buffer n xs s) (room : xs.length < n) (below : xs.length+1 < B) (hB : 3 < B)
    (pos : s.vars key=i) (bound : i+1 < B) (keyLen : key≠"len") :
    ∃ t, NativeRun B (seqs [emit (.lit 3),inc key]) s t 13 ∧ Buffer n (xs++[3]) t ∧
      Preserved (key::fieldKeys) s t ∧ t.vars key=i+1 := by
  let a := appendCell s 3
  let t := a.setVar key (i+1)
  have ap : a.vars key=i := by simpa only [a,appendCell,Env.setVar,Env.setArr,if_neg keyLen] using pos
  have emitRun := emit_run B n s xs (.lit 3) 3 buf room below (evalB_lit hB)
  have step := Lax808846Proofs.Reasoning.Run.assign (x := key) (evalB_bin (op := .add)
    (var_read ap (by omega)) (evalB_lit (by omega : 1<B)) (show i+1 < B from bound))
  have rt := emitRun.seq (step.seq Lax808846Proofs.Reasoning.Run.skip)
  exact ⟨t,rt, (buf.push 3 room).setVar key (i+1) keyLen,
    ((append_preserved s 3).more key).trans (Preserved.assign a key (i+1) (.head _)),by simp [t,Env.setVar]⟩

theorem row_run (B n d i : ℕ) (T : Tables) {vs : List ℕ} (s : Env) (xs : List ℕ)
    (chain : Chain T.heap (T.heap.head i) vs) (arrays : TableArrays B T s)
    (buf : Buffer n xs s) (rowPos : s.vars "row"=i) (width : s.vars "width"=d)
    (bound : i+1 < B) (size : T.heap.size < B) (labels : ∀ v∈vs, v < B)
    (room : xs.length+(rowWords d vs).length≤n) (below : xs.length+(rowWords d vs).length<B) (hB : 3<B) :
    ∃ t, NativeRun B row s t ((23*d+26)*vs.length+20) ∧ Buffer n (xs++rowWords d vs) t ∧
      Preserved rowKeys s t ∧ t.vars "row"=i+1 := by
  let a := s.setVar "ptr" (T.heap.head i)
  have iFit : i < B := by omega
  have head := evalB_get (var_read rowPos iFit) (arrays.heads i iFit) ((chain_bound chain).trans_lt size)
  have start := Lax808846Proofs.Reasoning.Run.assign (x := "ptr") head
  have fa : Preserved pointerKeys s a := Preserved.assign s "ptr" _ (.head _)
  simp only [rowWords,List.length_append,List.length_singleton] at room below
  obtain ⟨t,run,bout,fr⟩ := follow_row B n d T chain a xs (buf.setVar _ _ (by decide))
    (arrays.keep fa) (by simp [a,Env.setVar]) ((fa.vars _ (by decide)).trans width) (by omega) size labels
    (by omega) (by omega)
  let ys := xs++fields d vs
  have step := fa.trans fr
  have rt : t.vars "row"=i := (step.vars _ (by decide)).trans rowPos
  obtain ⟨z,fin,bz,fz,tz⟩ := close_row B n t ys "row" i bout
    (by change (xs++fields d vs).length<n; rw [List.length_append]; omega)
    (by change (xs++fields d vs).length+1<B; rw [List.length_append]; omega) hB rt bound (by decide)
  have keep : Preserved rowKeys t z := by
    refine ⟨?_,fz.arrays,fz.tape,fz.output⟩
    intro k hk; exact fz.vars k (fun h => hk (by
      rcases List.mem_cons.mp h with eq|h
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact .tail _ (.tail _ h)))
  refine ⟨z,(start.seq (run.seq fin)).mono ?_,by simpa [ys,rowWords,List.append_assoc] using bz,
    (step.more "row").trans keep,tz⟩
  change 3+((23*d+26)*vs.length+4+13)≤_
  omega

theorem edge_row_run (B n d i : ℕ) (T : Tables) (s : Env) (xs : List ℕ)
    (arrays : TableArrays B T s) (buf : Buffer n xs s) (arc : s.vars "arc"=i) (width : s.vars "width"=d)
    (bound : i+1<B) (afit : T.origin i<B) (bfit : T.heap.dest i<B)
    (room : xs.length+2*(d+1)+1≤n) (below : xs.length+2*(d+1)+1<B) (hB : 3<B) :
    ∃ t, NativeRun B edgeRow s t (46*d+49) ∧
      Buffer n (xs++rowWords d [T.origin i,T.heap.dest i]) t ∧
      Preserved ("arc"::fieldKeys) s t ∧ t.vars "arc"=i+1 := by
  have ix := var_read arc (by omega : i<B)
  have first := evalB_get ix (arrays.origin i (by omega)) afit
  obtain ⟨a,ra,ba,fa⟩ := field_run B n d _ s xs _ first buf width (by omega) (by omega) (by omega)
  let ys := xs++wordCode (fieldWord (labelOf d (T.origin i)))
  have yl : ys.length=xs.length+(d+1) := by simp [ys]
  have ap : a.vars "arc"=i := (fa.preserves.vars _ (by decide)).trans arc
  have aw : a.vars "width"=d := (fa.preserves.vars _ (by decide)).trans width
  have second := evalB_get (var_read ap (by omega : i<B)) ((arrays.keep fa.preserves).dest i (by omega)) bfit
  obtain ⟨b,rb,bb,fb⟩ := field_run B n d _ a ys _ second ba aw (by omega) (by omega) (by omega)
  let zs := ys++wordCode (fieldWord (labelOf d (T.heap.dest i)))
  have zl : zs.length=ys.length+(d+1) := by simp [zs]
  have keep := fa.preserves.trans fb.preserves
  have bp : b.vars "arc"=i := (keep.vars _ (by decide)).trans arc
  obtain ⟨t,tail,bt,ft,ct⟩ := close_row B n b zs "arc" i bb (by omega) (by omega) hB bp bound (by decide)
  refine ⟨t,(ra.seq (rb.seq tail)).mono ?_,?_,(keep.more "arc").trans ft,ct⟩
  · change 2+23*d+16+(2+23*d+16+13)≤46*d+49; omega
  · simpa only [zs,ys,rowWords,fields_cons,fields_nil,List.append_nil,List.append_assoc] using bt

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def tableGuard (key : String) : Cond := .lt (.var key) (.add (.var "nodes") (.lit 1))

/-- Each iteration has a fixed guard cost and a cost proportional to the
words actually appended in this row. Only the contents used by the caller
are carried as invariants. -/
theorem table_loop (B n N : ℕ) (key : String) (keys : List String) (body : Com) (I : Env → Prop)
    (nodes : ∀ t, I t → t.vars "nodes"=N)
    (inv : ∀ s t, I s → Preserved keys s t → I t)
    (limit : N+1 < B) (i : ℕ) (chunks : List (List ℕ))
    (endAt : i+chunks.length=N+1)
    (each : ∀ j bytes, chunks[j]?=some bytes → ∀ t ys, I t → t.vars key=i+j →
      Buffer n ys t → ys.length+bytes.length≤n → ys.length+bytes.length<B →
      ∃ z, NativeRun B body t z (26*bytes.length) ∧ Buffer n (ys++bytes) z ∧
        Preserved keys t z ∧ z.vars key=i+j+1)
    (s : Env) (xs : List ℕ) (start : I s) (pos : s.vars key=i) (buf : Buffer n xs s)
    (room : xs.length+chunks.flatten.length≤n) (below : xs.length+chunks.flatten.length<B) :
    ∃ t, NativeRun B (.while (tableGuard key) body) s t
        (26*chunks.flatten.length+6*chunks.length+6) ∧
      Buffer n (xs++chunks.flatten) t ∧ Preserved keys s t ∧ t.vars key=N+1 := by
  induction chunks generalizing i s xs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at endAt
    have le := Nat.lt_trans (Nat.lt_succ_self N) limit
    have expr := evalB_bin (op := .add) (var_read (nodes s start) le) (evalB_lit (by omega : 1<B)) limit
    have guard := evalB_condLt (var_read pos (by omega : i<B)) expr
    have no : (tableGuard key).evalB B s=some false := by simpa [tableGuard,endAt] using guard
    refine ⟨s,Lax808846Proofs.Reasoning.Run.while_false no,by simpa using buf,Preserved.refl ..,pos.trans endAt⟩
  | cons chunk chunks ih =>
    simp only [List.length_cons] at endAt
    simp only [List.flatten_cons,List.length_append] at room below
    have expr := evalB_bin (op := .add) (var_read (nodes s start) (by omega : N<B)) (evalB_lit (by omega : 1<B)) limit
    have guard := evalB_condLt (var_read pos (by omega : i<B)) expr
    have yes : (tableGuard key).evalB B s=some true := by
      simpa [tableGuard,show i<N+1 by omega] using guard
    obtain ⟨a,rt,ba,fa,ap⟩ := each 0 chunk rfl s xs start (by simpa using pos) buf (by omega) (by omega)
    obtain ⟨t,rest,bt,ft,last⟩ := ih (i+1) (by omega) (by
      intro j bytes hj v ys hv hpos hbuf hr hb
      have next := each (j+1) bytes (by simpa only [List.getElem?_cons_succ] using hj) v ys hv
        (by convert hpos using 1 <;> omega) hbuf hr hb
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using next) a (xs++chunk) (inv s a start fa)
      (by simpa using ap) ba (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    refine ⟨t,(OutputRAM.while_step yes rt rest).mono ?_,by simpa only [List.flatten_cons,List.append_assoc] using bt,
      fa.trans ft,last⟩
    change 1+5+26*chunk.length+(26*chunks.flatten.length+6*chunks.length+6)≤_
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega

def adjacencyChunks (es : List Arc) (N d : ℕ) :=
  (List.range (N+1)).map fun i => rowWords d (Buckets.neighbors es i)

def edgeChunks (es : List Arc) (d : ℕ) :=
  es.map fun e => rowWords d [e.1,e.2]

theorem encoded_chunks (es : List Arc) (N d : ℕ) :
    (adjacencyChunks es N d).flatten++[4]++(edgeChunks es d).flatten =
      wordCode (word (N+1) d es) := by
  simp only [adjacencyChunks,edgeChunks,field_rowWords,word,graphWord,rowsWord,wordCode,
    List.map_append,List.map_flatMap,List.flatMap_map,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,List.map_cons,List.map_nil] <;> rfl

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

structure PrintState (B : ℕ) (T : Tables) (d : ℕ) (s : Env) : Prop where
  arrays : TableArrays B T s
  nodes : s.vars "nodes"=T.heap.size
  width : s.vars "width"=d

private theorem PrintState.keep {B d : ℕ} {T : Tables} {s t : Env} {ks : List String}
    (st : PrintState B T d s) (fr : Preserved ks s t) (hw : "width"∉ks) (hn : "nodes"∉ks) :
    PrintState B T d t := ⟨st.arrays.keep fr,(fr.vars _ hn).trans st.nodes,(fr.vars _ hw).trans st.width⟩

theorem print_adjacency (B n d : ℕ) (T : Tables) (es : List Arc) (s : Env) (xs : List ℕ)
    (stored : Stored T es) (st : PrintState B T d s) (rowZero : s.vars "row"=0) (buf : Buffer n xs s)
    (endFit : T.heap.size+1<B) (labels : ∀ e∈es, e.2<B) (hB : 3<B)
    (room : xs.length+(adjacencyChunks es T.heap.size d).flatten.length≤n)
    (below : xs.length+(adjacencyChunks es T.heap.size d).flatten.length<B) :
    let chunks := adjacencyChunks es T.heap.size d
    ∃ t, NativeRun B (.while (tableGuard "row") row) s t (26*chunks.flatten.length+6*chunks.length+6) ∧
      Buffer n (xs++chunks.flatten) t ∧ Preserved rowKeys s t ∧ t.vars "row"=T.heap.size+1 := by
  intro chunks
  apply table_loop B n T.heap.size "row" rowKeys row (PrintState B T d) (fun _ v => v.nodes)
    (fun _ _ v fr => v.keep fr (by decide) (by decide)) endFit 0 chunks (by simp [chunks,adjacencyChunks])
    _ s xs st rowZero buf room below
  intro j bytes hit t ys ht pos hbuf hroom hbelow
  have hj := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [chunks,adjacencyChunks,List.length_map,List.length_range] at hj
  have atJ : bytes=rowWords d (Buckets.neighbors es j) := by
    simpa [chunks,adjacencyChunks,hj] using hit.symm
  subst bytes
  have label (v : ℕ) (hv : v∈Buckets.neighbors es j) : v<B := labels (j,v) ((Buckets.mem_neighbors ..).mp hv)
  obtain ⟨z,run,bb,fr,p⟩ := row_run B n d j T t ys (stored.chains.2 j) ht.arrays hbuf
    (by simpa using pos) ht.width (by omega) (by omega) label hroom hbelow hB
  refine ⟨z,run.mono ?_,bb,fr,by simpa using p⟩
  simp only [rowWords,List.length_append,List.length_singleton,fields_len]
  nlinarith [Nat.zero_le (d*(Buckets.neighbors es j).length)]

theorem print_edges (B n d : ℕ) (T : Tables) (es : List Arc) (s : Env) (xs : List ℕ)
    (stored : Stored T es) (st : PrintState B T d s) (arcOne : s.vars "arc"=1) (buf : Buffer n xs s)
    (endFit : T.heap.size+1<B) (labels : ∀ e∈es, e.1<B ∧ e.2<B) (hB : 3<B)
    (room : xs.length+(edgeChunks es d).flatten.length≤n)
    (below : xs.length+(edgeChunks es d).flatten.length<B) :
    let chunks := edgeChunks es d
    ∃ t, NativeRun B (.while (tableGuard "arc") edgeRow) s t (26*chunks.flatten.length+6*chunks.length+6) ∧
      Buffer n (xs++chunks.flatten) t ∧ Preserved ("arc"::fieldKeys) s t ∧ t.vars "arc"=T.heap.size+1 := by
  intro chunks
  have size := stored.chains.1
  apply table_loop B n T.heap.size "arc" ("arc"::fieldKeys) edgeRow (PrintState B T d) (fun _ v => v.nodes)
    (fun _ _ v fr => v.keep fr (by decide) (by decide)) endFit 1 chunks (by simp [chunks,edgeChunks,size,Nat.add_comm])
    _ s xs st arcOne buf room below
  intro j bytes hit t ys ht pos hbuf hroom hbelow
  change (es.map _)[j]?=some bytes at hit
  rw [List.getElem?_map,Option.map_eq_some_iff] at hit
  obtain ⟨e,he,rfl⟩ := hit
  have index := (List.getElem?_eq_some_iff.mp he).choose
  have fits := labels e (List.mem_of_getElem? he)
  have pair := stored.lookup j e he
  have aa : T.origin (j+1)=e.1 := congrArg Prod.fst pair
  have bb : T.heap.dest (j+1)=e.2 := congrArg Prod.snd pair
  simp only [rowWords,List.length_append,fields_len,List.length_cons,List.length_nil,List.length_singleton] at hroom hbelow
  obtain ⟨z,run,buf',fr,p⟩ := edge_row_run B n d (j+1) T t ys ht.arrays hbuf (by simpa [Nat.add_comm] using pos) ht.width
    (by omega) (aa.symm ▸ fits.1) (bb.symm ▸ fits.2) (by omega) (by omega) hB
  refine ⟨z,run.mono ?_,by simpa only [aa,bb] using buf',fr,by simpa [Nat.add_comm] using p⟩
  simp only [rowWords,List.length_append,fields_len,List.length_cons,List.length_nil,List.length_singleton]
  omega

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def digits (x : ℕ) := if x=0 then 0 else x.log2+1

theorem digits_succ {x : ℕ} (positive : 0 < x) : digits x=digits (x/2)+1 := by
  by_cases h : x/2=0
  · have hx : x=1 := by omega
    subst x; decide
  · have sh : x >>> 1=x/2 := by simp [Nat.shiftRight_eq_div_pow]
    have hp := Nat.log2_eq_succ_log2_shiftRight (n := x) (by rwa [sh])
    simp only [digits,positive.ne',h,if_false,sh] at hp ⊢
    omega

theorem digits_scale (x : ℕ) : digits (x+2)=logFactor x := by
  simp [digits,logFactor,Nat.add_comm]

def widthState (s : Env) (v k : ℕ) := (s.setVar "quotient" v).setVar "width" k

private theorem width_update (s : Env) (x k k' x' : ℕ) :
    ((widthState s x k).setVar "width" k').setVar "quotient" x'=widthState s x' k' := by
  simp only [widthState,Env.setVar,Env.mk.injEq,and_true]
  funext key
  by_cases hw : key="width" <;> by_cases hq : key="quotient" <;> simp_all

private def widthTest : Cond := .lt (.lit 0) (.var "quotient")
private def widthStep : Com := seqs [inc "width",.assign "quotient" (.div (.var "quotient") (.lit 2))]

private theorem width_body (s : Env) (B x k : ℕ) (hB : 2 < B) (hx : x < B) (hk : k+1 < B) :
    Lax808846Proofs.Reasoning.Run B widthStep (widthState s x k) (widthState s (x/2) (k+1)) 9 := by
  let t := widthState s x k
  let u := t.setVar "width" (k+1)
  have count : (Lax808846Proofs.Imp.Expr.var "width").evalB B t=some k := by
    have eq : t.vars "width"=k := by simp [t,widthState,Env.setVar]
    simpa only [eq] using evalB_var (σ := t) (x := "width") (by rw [eq]; omega : t.vars "width" < B)
  have quo : (Lax808846Proofs.Imp.Expr.var "quotient").evalB B u=some x := by
    have eq : u.vars "quotient"=x := by simp [t,u,widthState,Env.setVar]
    simpa only [eq] using evalB_var (σ := u) (x := "quotient") (by rwa [eq] : u.vars "quotient" < B)
  have incRun : Lax808846Proofs.Reasoning.Run B (inc "width") t u 4 := Lax808846Proofs.Reasoning.Run.assign
    (evalB_bin (op := .add) count (evalB_lit (by omega : 1 < B)) hk)
  have half : x/2 < B := (Nat.div_le_self _ _).trans_lt hx
  have divRun : Lax808846Proofs.Reasoning.Run B (.assign "quotient" (.div (.var "quotient") (.lit 2))) u
      (u.setVar "quotient" (x/2)) 4 := Lax808846Proofs.Reasoning.Run.assign (evalB_bin (op := .div) quo (evalB_lit hB) half)
  exact (incRun.seq (divRun.seq Lax808846Proofs.Reasoning.Run.skip)).congr (width_update ..)

private theorem width_while (s : Env) (B x k : ℕ) (hB : 2 < B) (hx : x < B)
    (hk : k+digits x < B) :
    Lax808846Proofs.Reasoning.Run B (.while widthTest widthStep) (widthState s x k) (widthState s 0 (k+digits x))
      (13*digits x+4) := by
  let t := widthState s x k
  have v : t.vars "quotient"=x := by simp [t,widthState,Env.setVar]
  have read : (Lax808846Proofs.Imp.Expr.var "quotient").evalB B t=some x := by
    simpa only [v] using evalB_var (σ := t) (x := "quotient") (by rwa [v] : t.vars "quotient" < B)
  have test := evalB_condLt (evalB_lit (σ := t) (by omega : 0 < B)) read
  by_cases zero : x=0
  · have falseTest : widthTest.evalB B t=some false := by simpa [widthTest,zero] using test
    have hz : digits x=0 := by simp [digits,zero]
    have eq : t=widthState s 0 (k+digits x) := by dsimp [t]; rw [zero]; simp [digits]
    have stop := (Lax808846Proofs.Reasoning.Run.while_false (c := widthStep) falseTest).congr eq
    have cost : 1+widthTest.size=4 := rfl
    simpa only [hz,Nat.mul_zero,Nat.zero_add,cost] using stop
  · have pos : 0 < x := by omega
    have hd := digits_succ pos
    have yes : widthTest.evalB B t=some true := by simpa [widthTest,pos] using test
    have one := width_body s B x k hB hx (by omega)
    have half : x/2 < x := Nat.div_lt_self pos (by decide)
    have rest := width_while s B (x/2) (k+1) hB (half.trans hx) (by omega)
    have r := OutputRAM.while_step yes one rest
    have endEq : k+1+digits (x/2)=k+digits x := by omega
    have cost : 1+widthTest.size+9+(13*digits (x/2)+4)=13*digits x+4 := by
      change 1+3+9+(13*digits (x/2)+4)=_
      omega
    simpa only [endEq,cost] using r
termination_by x

/-- The bit-count loop has an exact native-source execution bound linear
in the number of binary digits, including both initialization assignments. -/
theorem width_run (s : Env) (B x : ℕ) (input : E) (value : input.evalB B s=some x)
    (hB : 2 < B) (hx : x < B) (bits : digits x < B) :
    Lax808846Proofs.Reasoning.Run B (widthLoop input) s (widthState s 0 (digits x)) (input.size+13*digits x+8) := by
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "quotient") value
  have init := Lax808846Proofs.Reasoning.Run.assign (σ := s.setVar "quotient" x) (x := "width") (evalB_lit (by omega : 0 < B))
  have scan := width_while s B x 0 hB hx (by omega)
  have all := first.seq (init.seq (scan.seq Lax808846Proofs.Reasoning.Run.skip))
  have cost : 1+input.size+(2+(13*digits x+4+1))=input.size+13*digits x+8 := by omega
  simpa only [widthLoop,seqs,widthTest,widthStep,widthState,Nat.zero_add,cost,Lax808846Proofs.Imp.Expr.size] using all

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def printCode : List Com := [widthLoop (.add (.var "nodes") (.lit 2)),
  .while (tableGuard "row") row,emit (.lit 4),.assign "arc" (.lit 1),.while (tableGuard "arc") edgeRow]

theorem print_graph (B : ℕ) (T : Tables) (es : List Arc) (s : Env) (stored : Stored T es)
    (state : EdgesIn B T s) (buf : Buffer B [] s) (rpos : s.vars "row"=0)
    (word : List ℕ) (encode : word=wordCode (Buckets.word (T.heap.size+1) (logFactor T.heap.size) es))
    (size : T.heap.size+2<B) (room : word.length<B) (labels : ∀ e∈es, e.1<B ∧ e.2<B) (hB : 4<B) :
    ∃ t, NativeRun B (seqs printCode) s t (100*(word.length+T.heap.size+2)) ∧
      Buffer B word t ∧ t.arrs "guest"=s.arrs "guest" ∧ t.out=s.out := by
  let N := T.heap.size
  let d := logFactor N
  let A := adjacencyChunks es N d
  let E := edgeChunks es d
  have concat : A.flatten++[4]++E.flatten=word := (encoded_chunks es N d).trans encode.symm
  have len := congrArg List.length concat
  simp only [List.length_append,List.length_singleton] at len
  have al : A.length=N+1 := by simp [A,adjacencyChunks]
  have el : E.length=N := by simp [E,edgeChunks,N,stored.chains.1]
  have lg : d≤N+2 := by
    have pos : 0<N+2 := by omega
    have hh := (Nat.log2_lt (n := N+2) pos.ne').mpr Nat.lt_two_pow_self
    dsimp [d,logFactor]; omega
  have digitsEq : digits (N+2)=d := digits_scale N
  have bound : N+2<B := size
  have ns := evalB_bin (op := .add) (var_read state.nodes (by omega : T.heap.size<B)) (evalB_lit (by omega : 2<B)) size
  let a := widthState s 0 d
  have wRun : NativeRun B (widthLoop (.add (.var "nodes") (.lit 2))) s a (3+13*d+8) := by
    simpa only [a,Lax808846Proofs.Imp.Expr.add,Lax808846Proofs.Imp.Expr.size,digitsEq] using width_run s B (N+2) _ ns (by omega) bound (by rw [digitsEq]; omega)
  have ap : a.vars "row"=0 := by simpa [a,widthState] using rpos
  have sta : PrintState B T d a := ⟨⟨state.read.heads,state.read.links,state.read.dest,state.read.origin⟩,by simpa [a,widthState] using state.nodes,by simp [a,widthState]⟩
  have ba : Buffer B [] a := (buf.setVar _ _ (by decide : "quotient"≠"len")).setVar _ _ (by decide : "width"≠"len")
  obtain ⟨b,run1,buffer1,fr1,_⟩ := print_adjacency B B d T es a [] stored sta ap ba (by omega)
    (fun e he => (labels e he).2) (by omega)
    (by change 0+A.flatten.length≤B; omega) (by change 0+A.flatten.length<B; omega)
  have bb : Buffer B A.flatten b := by simpa using buffer1
  let c := appendCell b 4
  have sep := emit_run B B b A.flatten (.lit 4) 4 bb (by omega) (by omega) (evalB_lit hB)
  let f := c.setVar "arc" 1
  have arc := Lax808846Proofs.Reasoning.Run.assign (σ := c) (x := "arc") (evalB_lit (by omega : 1<B))
  have bf : Buffer B (A.flatten++[4]) f := (bb.push 4 (by omega)).setVar "arc" 1 (by decide)
  have cf := (append_preserved b 4).more "arc"
  have fa : Preserved ("arc"::fieldKeys) c f := Preserved.assign c "arc" 1 (.head _)
  have fc := cf.trans fa
  have wB : b.vars "width"=d := (fr1.vars _ (by decide)).trans sta.width
  have nB : b.vars "nodes"=N := (fr1.vars _ (by decide)).trans sta.nodes
  have fs : PrintState B T d f := ⟨(sta.arrays.keep fr1).keep fc,(fc.vars _ (by decide)).trans nB,
    (fc.vars _ (by decide)).trans wB⟩
  obtain ⟨t,run2,buffer2,fr2,_⟩ := print_edges B B d T es f (A.flatten++[4]) stored fs
    (by simp [f]) bf (by omega) labels (by omega)
    (by change (A.flatten++[4]).length+E.flatten.length≤B; simp only [List.length_append,List.length_singleton]; omega)
    (by change (A.flatten++[4]).length+E.flatten.length<B; simp only [List.length_append,List.length_singleton]; omega)
  have go := wRun.seq (run1.seq (sep.seq (arc.seq (run2.seq Lax808846Proofs.Reasoning.Run.skip))))
  have guest := (fr2.arrays "guest" (by decide)).trans ((fc.arrays _ (by decide)).trans (fr1.arrays _ (by decide)))
  refine ⟨t,go.mono ?_,?_,guest,fr2.output.trans (fc.output.trans fr1.output)⟩
  · change 3+13*d+8+(26*A.flatten.length+6*A.length+6+(8+(2+(26*E.flatten.length+6*E.length+6+1))))≤100*(word.length+N+2)
    omega
  · rw [←concat]; exact buffer2

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Triangle.Machine

open Buckets Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem join_seqs {B I J : ℕ} (xs ys : List Com) {s t u : Env}
    (first : NativeRun B (seqs xs) s t I) (last : NativeRun B (seqs ys) t u J) :
    NativeRun B (seqs (xs++ys)) s u (I+J) := by
  induction xs generalizing s I with
  | nil =>
    obtain ⟨_,_,h⟩ := first
    cases h
    exact last.mono (by omega)
  | cons c xs ih =>
    obtain ⟨_,bound,run⟩ := first
    cases run with
    | seq a tail =>
      exact ((Lax808846Proofs.Reasoning.Run.of_bigStepB a).seq (ih (Lax808846Proofs.Reasoning.Run.of_bigStepB tail))).mono (by omega)

def maskCode (guestConstant : ℕ) : List Com := [widthLoop (.add (.var "len") (.lit 15)),
  .assign "wordMask" (.sub (.shiftl (.lit 1) (.mul (.lit (guestConstant+1)) (.var "width"))) (.lit 1))]

theorem mask_phase (B a : ℕ) (s : Env) (xs : List ℕ) (buf : Buffer B xs s)
    (big : 2^(wordBits a (xs.length+13))<B) (arg : xs.length+15<B) (param : a+1<B) :
    ∃ t, NativeRun B (seqs (maskCode a)) s t (30*(xs.length+17)) ∧
      Buffer B xs t ∧ t.vars "wordMask"=2^(wordBits a (xs.length+13))-1 ∧
      t.arrs "guest"=s.arrs "guest" ∧ t.out=s.out := by
  let d := logFactor (xs.length+13)
  let g := wordBits a (xs.length+13)
  have dig : digits (xs.length+15)=d := digits_scale (xs.length+13)
  have lb : d≤xs.length+16 := by
    have h := Nat.log2_le_self (xs.length+15)
    change 1+(xs.length+15).log2≤xs.length+16; omega
  have dfit : d<B := by
    have h := (Nat.log2_lt (n := xs.length+15) (by omega)).mpr Nat.lt_two_pow_self
    change 1+(xs.length+15).log2<B; omega
  have gf : g<2^g := Nat.lt_two_pow_self
  have tfit : g<B := gf.trans big
  have nVal := evalB_bin (op := .add) (var_read buf.1 (by omega : xs.length<B)) (evalB_lit (by omega : 15<B)) arg
  let z := widthState s 0 d
  have wr : NativeRun B (widthLoop (.add (.var "len") (.lit 15))) s z (3+13*d+8) := by
    simpa only [z,Lax808846Proofs.Imp.Expr.add,Lax808846Proofs.Imp.Expr.size,dig] using width_run s B (xs.length+15) _ nVal (by omega) arg (by rwa [dig])
  have width : z.vars "width"=d := by simp [z,widthState]
  have mul := evalB_bin (op := .mul) (evalB_lit (σ := z) param) (var_read width dfit) (show (a+1)*d<B from tfit)
  have shift := evalB_bin (op := .shiftl) (evalB_lit (σ := z) (by omega : 1<B)) mul
    (by change 1*2^g<B; simpa only [one_mul] using big)
  have sub := evalB_bin (op := .sub) shift (evalB_lit (by omega : 1<B))
    (by change 1*2^g-1<B; rw [one_mul]; exact (Nat.sub_le _ _).trans_lt big)
  let t := z.setVar "wordMask" (2^g-1)
  have one := Lax808846Proofs.Reasoning.Run.assign (x := "wordMask") sub
  have code := wr.seq (one.seq Lax808846Proofs.Reasoning.Run.skip)
  have zz : Buffer B xs z := (buf.setVar _ _ (by decide : "quotient"≠"len")).setVar _ _ (by decide : "width"≠"len")
  refine ⟨t,?_,zz.setVar _ _ (by decide : "wordMask"≠"len"),by simp [t,g],rfl,rfl⟩
  have stepped : NativeRun B (seqs (maskCode a)) s t (3+13*d+8+(8+1)) := by
    simpa only [maskCode,seqs,t,g,d,wordBits,Bop.apply,Lax808846Proofs.Imp.Expr.sub,Lax808846Proofs.Imp.Expr.shiftl,Lax808846Proofs.Imp.Expr.mul,Lax808846Proofs.Imp.Expr.size,one_mul] using code
  exact stepped.mono (by omega)

theorem prepare_graph (a : ℕ) (g : InputGraph) :
    let B := workBound a g
    let xs := wordCode (rankedWord g)
    ∃ t, NativeRun B (prepare a) (initialEnv B g) t (250*(xs.length+2*g.edges.length+30)) ∧
      Buffer B xs t ∧ t.vars "wordMask"=2^(wordBits a (xs.length+13))-1 ∧
      t.arrs "guest"=List.replicate B 0 ∧ t.out=[] := by
  intro B xs
  let T := builtTables g
  let es := rankedArcs g
  have length : xs.length=(rankedWord g).length := List.length_map ..
  have bounds (x v y m p : ℕ) : let M := x+v+y+2*m+p+40
      x<M ∧ v<M ∧ 2*m+2<M ∧ y+15<M ∧ p+1<M := by dsimp; omega
  have calcB := bounds (2^wordBits a ((rankedWord g).length+13)) g.vertices (rankedWord g).length g.edges.length a
  have big : 2^wordBits a (xs.length+13)<B := by rw [length]; exact calcB.1
  have vfit : g.vertices<B := calcB.2.1
  have mfit : 2*g.edges.length+2<B := calcB.2.2.1
  have textFit : xs.length+15<B := by rw [length]; exact calcB.2.2.2.1
  have aFit : a+1<B := calcB.2.2.2.2
  have stored := built_stored g
  have size : T.heap.size=2*g.edges.length := stored.chains.1.trans (ranked_arcs_length g)
  obtain ⟨s,read,states,buf,zero,guest,out⟩ := read_graph g B vfit (by omega)
  have decoded : xs=wordCode (Buckets.word (T.heap.size+1) (logFactor T.heap.size) es) := by
    rw [size]; rfl
  have vals (e : Arc) (he : e∈es) : e.1<B ∧ e.2<B := by
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp he
    exact ⟨(rank_bound g u).trans_lt (by omega),(rank_bound g v).trans_lt (by omega)⟩
  obtain ⟨z,printed,bz,gz,oz⟩ := print_graph B T es s stored states buf zero xs decoded
    (by omega) (by omega) vals (by omega)
  obtain ⟨t,masked,bt,mt,gt,ot⟩ := mask_phase B a z xs bz big textFit aFit
  have first := join_seqs [.read "vertices",.read "edges",.while edgeGuard loadEdge] printCode read printed
  have all := join_seqs ([.read "vertices",.read "edges",.while edgeGuard loadEdge]++printCode) (maskCode a) first masked
  refine ⟨t,all.mono ?_,bt,mt,gt.trans (gz.trans guest),ot.trans (oz.trans out)⟩
  change 81*g.edges.length+7+100*(xs.length+T.heap.size+2)+30*(xs.length+17)≤250*(xs.length+2*g.edges.length+30)
  omega

end BackreferenceMatching.Triangle.Machine
end

section
namespace BackreferenceMatching.Orthogonal

variable {α : Type} [DecidableEq α]

/-- The unique pivot pins down both halves of any captured substring. -/
theorem split_at_pivot (p : α) {l r l' r' : List α} (hl : p ∉ l) (hl' : p ∉ l')
    (h : l ++ p :: r = l' ++ p :: r') : l=l' ∧ r=r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons a xs =>
      have eq := (List.cons.inj h).1
      exact (hl' (by simp [eq])).elim
  | cons a xs ih =>
    cases l' with
    | nil =>
      have eq := (List.cons.inj h).1
      exact (hl (by simp [eq])).elim
    | cons b ys =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,tailEq⟩ := h
      obtain ⟨hx,hr⟩ := ih (fun hh => hl (.tail _ hh)) (fun hh => hl' (.tail _ hh)) tailEq
      exact ⟨congrArg _ hx,hr⟩

def window (p : α) (left right : List α) := left ++ p :: right

/-- If the value of a variable spans the unique pivot, reading it in another
copy of the table forces exactly the same two positions. -/
theorem read_window (p : α) {wholeL wholeR left right pre post : List α}
    (hL : p ∉ wholeL) (hpre : p ∉ pre) (hl : p ∉ left) :
    window p wholeL wholeR = pre ++ window p left right ++ post ↔
      wholeL = pre ++ left ∧ wholeR = right ++ post := by
  constructor
  · intro he
    apply split_at_pivot p hL (by simpa using And.intro hpre hl)
    simpa [window,List.append_assoc] using he
  · rintro ⟨rfl,rfl⟩
    simp [window,List.append_assoc]

/-- The two letters adjoining a saved pivot-spanning substring are fixed by
the row. This gives the soundness direction for both coordinate guards. -/
theorem neighbors_of_saved (p a b a' b' : α) (left right pre post pre' post' : List α)
    (hleft : p ∉ left) (hpre : p ∉ pre) (hpre' : p ∉ pre') (ha : p ≠ a) (ha' : p ≠ a')
    (h : (pre++[a]) ++ window p left right ++ b::post =
      (pre'++[a']) ++ window p left right ++ b'::post') : a=a' ∧ b=b' := by
  have he : ((pre++[a])++left) ++ p :: (right++b::post) =
      ((pre'++[a'])++left) ++ p :: (right++b'::post') := by
    simpa [window,List.append_assoc] using h
  obtain ⟨hl,hr⟩ := split_at_pivot p (by simp [hpre,ha,hleft]) (by simp [hpre',ha',hleft]) he
  have ends := congrArg List.reverse (List.append_cancel_right hl)
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,List.cons.injEq] at ends
  exact ⟨ends.1,(List.cons.inj (List.append_cancel_left hr)).1⟩

/-- Growing the captured substring by one bit on either side is precisely a
simultaneous step to the next coordinate of the two selected vectors. -/
theorem grow_window (p a b : α) (l r : List α) :
    [a] ++ window p l r ++ [b] = window p (a::l) (r++[b]) := by
  simp [window,List.append_assoc]

/-- Rightmost bits of the reversed left vector and leftmost bits of the right
vector are accumulated around the same pivot. -/
def atCoordinate (p : α) (baseL baseR a b : List α) (j : ℕ) : List α :=
  window p ((a.take j).reverse ++ baseL) (baseR ++ b.take j)

theorem next_coordinate (p : α) (baseL baseR a b : List α) (j : ℕ) (ha : j < a.length) (hb : j < b.length) :
    atCoordinate p baseL baseR a b (j+1) =
      [a[j]] ++ atCoordinate p baseL baseR a b j ++ [b[j]] := by
  unfold atCoordinate
  rw [List.take_succ_eq_append_getElem ha,List.take_succ_eq_append_getElem hb]
  simp only [window,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,List.append_assoc]

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

abbrev E := Expr 5

def seqs : List E → E
  | [] => .eps
  | a::l => .seq a (seqs l)

def alts : List E → E
  | [] => .zero
  | a::l => .alt a (alts l)

def bit : E := .alt (.letter 0) (.letter 1)
def gamma : E := .alt bit (.letter 2)
def skip : E := .star gamma
def bits : E := .star bit

def guess (i : ℕ) : E := seqs [skip,.capture i (seqs [.letter 2,skip,.letter 3,skip,.letter 2]),skip,.letter 4]

inductive CheckMode where
  | leftZero | rightZero | eitherBit

def check (i : ℕ) (m : CheckMode) : E :=
  let a : E := match m with | .leftZero => .letter 0 | _ => bit
  let b : E := match m with | .rightZero => .letter 0 | _ => bit
  seqs [skip,.letter 2,bits,.capture i (seqs [a,.read i,b]),bits,.letter 2,skip,.letter 4]

def checkPair (selected i : ℕ) : E :=
  if selected=i then .alt (check i .leftZero) (check i .rightZero) else check i .eitherBit

def checkLayer (k selected : ℕ) : E := seqs ((List.range k).map (checkPair selected))

def roundPattern (k : ℕ) := alts ((List.range k).map (checkLayer k))

def expression (k : ℕ) : E := .seq (seqs ((List.range k).map guess)) (.star (roundPattern k))

/-- A run with a specified number of reads can be generated from every store. -/
def Generates (e : E) (n : ℕ) : Prop := ∀ ρ, ∃ w σ, Run e ρ w σ n

theorem Generates.seq {e f : E} {m n : ℕ} (h : Generates e m) (g : Generates f n) :
    Generates (.seq e f) (m+n) := by
  intro ρ
  obtain ⟨u,σ,hu⟩ := h ρ
  obtain ⟨v,τ,hv⟩ := g σ
  exact ⟨u++v,τ,.seq hu hv⟩

theorem Generates.capture {e : E} {m : ℕ} (h : Generates e m) (i : ℕ) : Generates (.capture i e) m := by
  intro ρ
  obtain ⟨u,σ,hu⟩ := h ρ
  exact ⟨_,_,.capture i hu⟩

theorem Generates.left {e f : E} {m : ℕ} (h : Generates e m) : Generates (.alt e f) m := by
  intro ρ
  obtain ⟨u,σ,hu⟩ := h ρ
  exact ⟨_,_,.left hu⟩

theorem genLetter (c : Fin 5) : Generates (.letter c) 0 := fun ρ => ⟨_,_,.letter ρ c⟩
theorem genEps : Generates .eps 0 := fun ρ => ⟨_,_,.eps ρ⟩
theorem genStar (e : E) : Generates (.star e) 0 := fun ρ => ⟨_,_,.starZero e ρ⟩
theorem genRead (i : ℕ) : Generates (.read i) 1 := fun ρ => ⟨_,_,.read i ρ⟩

theorem Generates.repeat {e : E} {n : ℕ} (h : Generates e n) (r : ℕ) : Generates (.star e) (r*n) := by
  induction r with
  | zero => simpa using genStar e
  | succ r ih =>
    intro ρ
    obtain ⟨u,σ,hu⟩ := h ρ
    obtain ⟨v,τ,hv⟩ := ih σ
    exact ⟨u++v,τ,by simpa [Nat.succ_mul,Nat.add_comm] using Run.starStep hu hv⟩

theorem genSeqs {α : Type} (f : α → E) (n : ℕ) (xs : List α) (h : ∀ x ∈ xs, Generates (f x) n) :
    Generates (seqs (xs.map f)) (xs.length*n) := by
  induction xs with
  | nil => simpa [seqs] using genEps
  | cons x l ih =>
    have ht := ih (fun y hy => h y (.tail _ hy))
    simpa [seqs,Nat.succ_mul,Nat.add_comm] using (h x (.head _)).seq ht

theorem genAlts (xs : List E) {e : E} (he : e ∈ xs) {n : ℕ} (h : Generates e n) : Generates (alts xs) n := by
  induction xs with
  | nil => simp at he
  | cons x l ih =>
    rcases List.mem_cons.mp he with rfl|hr
    · exact h.left
    · intro ρ; obtain ⟨u,σ,hu⟩ := ih hr ρ; exact ⟨_,_,.right hu⟩

theorem genGuess (i : ℕ) : Generates (guess i) 0 := by
  have mid := (genLetter 2).seq ((genStar gamma).seq ((genLetter 3).seq ((genStar gamma).seq ((genLetter 2).seq genEps))))
  exact (genStar gamma).seq ((mid.capture i).seq ((genStar gamma).seq ((genLetter 4).seq genEps)))

theorem genCheck (i : ℕ) (m : CheckMode) : Generates (check i m) 1 := by
  have gb : Generates bit 0 := (genLetter 0).left
  have inner (a b : E) (ha : Generates a 0) (hb : Generates b 0) :=
    (ha.seq ((genRead i).seq (hb.seq genEps))).capture i
  have rest (e : E) (he : Generates e 1) :=
    (genStar gamma).seq ((genLetter 2).seq ((genStar bit).seq (he.seq
      ((genStar bit).seq ((genLetter 2).seq ((genStar gamma).seq ((genLetter 4).seq genEps)))))))
  cases m with
  | leftZero => exact rest _ (inner _ _ (genLetter 0) gb)
  | rightZero => exact rest _ (inner _ _ gb (genLetter 0))
  | eitherBit => exact rest _ (inner _ _ gb gb)

theorem round_generates (k : ℕ) (hk : 0<k) : Generates (roundPattern k) k := by
  have hp (i : ℕ) : Generates (checkPair 0 i) 1 := by
    unfold checkPair
    split
    · exact (genCheck i .leftZero).left
    · exact genCheck i .eitherBit
  apply genAlts _ (List.mem_map.mpr ⟨0,List.mem_range.mpr hk,rfl⟩)
  simpa [checkLayer] using genSeqs (checkPair 0) 1 (List.range k) (fun i _ => hp i)

theorem expression_unbounded (k : ℕ) (hk : 0<k) : UnboundedUse (expression k) := by
  intro n h
  have start : Generates (seqs ((List.range k).map guess)) 0 := by
    simpa using genSeqs guess 0 (List.range k) (fun i _ => genGuess i)
  obtain ⟨w,τ,run⟩ := (start.seq ((round_generates k hk).repeat (n+1))) (initial 5)
  have bound := h w τ _ run
  have lower := Nat.mul_le_mul_left (n+1) hk
  omega

@[simp] theorem variable_seqs (x : ℕ) (l : List E) :
    x ∈ (seqs l).variables ↔ ∃ a ∈ l, x ∈ a.variables := by
  induction l <;> simp_all [seqs,Expr.variables]

@[simp] theorem variable_alts (x : ℕ) (l : List E) :
    x ∈ (alts l).variables ↔ ∃ a ∈ l, x ∈ a.variables := by
  induction l <;> simp_all [alts,Expr.variables]

@[simp] theorem variable_guess (x i : ℕ) : x ∈ (guess i).variables ↔ x=i := by
  simp [guess,seqs,skip,gamma,bit,Expr.variables]

@[simp] theorem variable_checkPair (x i s : ℕ) : x ∈ (checkPair s i).variables ↔ x=i := by
  by_cases h : s=i <;> simp [h,checkPair,check,seqs,skip,bits,gamma,bit,Expr.variables]

@[simp] theorem variable_layer (x k selected : ℕ) : x ∈ (checkLayer k selected).variables ↔ x<k := by
  simp [checkLayer]

theorem variables_expression (k x : ℕ) : x ∈ (expression k).variables ↔ x<k := by
  simp [expression,roundPattern,Expr.variables]

private theorem eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  have go (xs acc : List ℕ) (hn : acc.Nodup) : (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
    induction xs generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using hn
    | cons a xs ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih acc hn
      · rename_i h
        apply ih
        refine List.nodup_cons.mpr ⟨?_,hn⟩
        intro ha
        have ht : acc.any (fun b => a == b) = true := List.any_eq_true.mpr ⟨a,ha,by simp⟩
        simp_all
  exact go l [] (by simp)

theorem expression_variables (k : ℕ) : (expression k).variableCount = k := by
  have he : (expression k).variables.eraseDups.toFinset = Finset.range k := by
    ext x
    simp [variables_expression]
  rw [Expr.variableCount,← List.toFinset_card_of_nodup (eraseDups_nodup _),he,Finset.card_range]

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

abbrev W := Word 5
abbrev Store := Valuation 5
abbrev Letter := Option Bool

def letterCode : Letter → Fin 5
  | none => 2
  | some b => Triangle.bitLetter b

def letters (l : List Letter) : W := l.map letterCode

private theorem gamma_spec : PurePattern gamma (fun t : Letter => [letterCode t]) := by
  intro ρ w σ
  constructor
  · rintro ⟨k,hr⟩
    rcases run_alt_iff.mp hr with hb|hs
    · obtain ⟨b,rfl,rfl⟩ := (Triangle.bit_spec ρ w σ).mp ⟨k,hb⟩
      exact ⟨some b,rfl,rfl⟩
    · cases hs
      exact ⟨none,rfl,rfl⟩
  · rintro ⟨t,hw,hσ⟩
    subst w
    subst σ
    cases t with
    | none => exact ⟨0,.right (.letter _ _)⟩
    | some b =>
      obtain ⟨k,h⟩ := (Triangle.bit_spec ρ [Triangle.bitLetter b] ρ).mpr ⟨b,rfl,rfl⟩
      exact ⟨k,.left h⟩

theorem skip_spec : PurePattern skip letters := by
  have he : (fun l : List Letter => l.flatMap (fun t => [letterCode t])) = letters := by
    funext l
    induction l with
    | nil => rfl
    | cons a l ih => simpa [letters] using congrArg (List.cons (letterCode a)) ih
  rw [← he]
  exact gamma_spec.star

theorem leading {α : Type} {e : E} {w : Store → α → W} {out : Store → α → Store}
    (h : PatternSpec e w out) (c : Fin 5) :
    PatternSpec (.seq (.letter c) e) (fun ρ t => c::w ρ t) out := by
  intro ρ u τ
  constructor
  · intro hr
    obtain ⟨a,b,σ,ha,hb,rfl⟩ := produces_seq.mp hr
    obtain ⟨rfl,rfl⟩ := (readOnly_letter c _ _ _).mp ha
    obtain ⟨t,rfl,rfl⟩ := (h _ _ _).mp hb
    exact ⟨t,rfl,rfl⟩
  · rintro ⟨t,rfl,rfl⟩
    exact produces_seq.mpr ⟨[c],_,ρ,⟨0,.letter _ _⟩,(h _ _ _).mpr ⟨t,rfl,rfl⟩,rfl⟩

theorem end_spec : PurePattern (.eps : E) (fun _ : Unit => []) := by
  intro ρ w σ
  have h := readOnly_eps (q := 5) ρ w σ
  change Produces .eps ρ w σ ↔ w = [] ∧ σ = ρ at h
  simpa using h

structure GuessWitness where
  before : List Letter
  left : List Letter
  right : List Letter
  afterPart : List Letter

def GuessWitness.capture (v : GuessWitness) : W :=
  2 :: (letters v.left ++ 3 :: (letters v.right ++ [2]))

def GuessWitness.word (v : GuessWitness) : W :=
  letters v.before ++ v.capture ++ letters v.afterPart ++ [4]

/-- A guess consumes one delimited row and writes exactly the substring
between its two chosen separators into the indicated variable. -/
theorem guess_spec (i : ℕ) : PatternSpec (guess i) (fun _ v => v.word)
    (fun ρ (v : GuessWitness) => Function.update ρ i v.capture) := by
  let middle := leading (PatternSpec.seq skip_spec (leading
    (PatternSpec.seq skip_spec (leading end_spec 2)) 3)) 2
  let inside := PatternSpec.capture middle i
  let allRows := PatternSpec.seq skip_spec (PatternSpec.seq inside
    (PatternSpec.seq skip_spec (leading end_spec 4)))
  let pack := fun v : GuessWitness =>
    (v.before,((v.left,(v.right,())),(v.afterPart,())))
  have onto : Function.Surjective pack := by
    rintro ⟨pre,⟨⟨l,r,u⟩,post,z⟩⟩
    exact ⟨⟨pre,l,r,post⟩,by cases u; cases z; rfl⟩
  have h := allRows.reindex pack onto
  simpa [guess,seqs,pack,GuessWitness.capture,GuessWitness.word,List.append_assoc] using h

/-- Neither marker used to delimit rows can occur in a wildcard. -/
theorem letters_lt (l : List Letter) (v : Fin 5) (h : v ∈ letters l) : v.val < 3 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  cases a with
  | none => decide
  | some b => cases b <;> decide

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

def CheckMode.forceLeft : CheckMode → Bool
  | .leftZero => true
  | _ => false

def CheckMode.forceRight : CheckMode → Bool
  | .rightZero => true
  | _ => false

def guardBit (forced : Bool) : E := if forced then .letter 0 else bit

def chosenBit (forced value : Bool) : Fin 5 := Triangle.bitLetter (if forced then false else value)

private theorem guarded_spec (forced : Bool) : PurePattern (guardBit forced)
    (fun value : Bool => [chosenBit forced value]) := by
  cases forced with
  | false => exact Triangle.bit_spec
  | true =>
    intro ρ w τ
    change Produces (.letter 0) ρ w τ ↔ ∃ _ : Bool, w=[0] ∧ τ=ρ
    exact (readOnly_letter 0 _ _ _).trans ⟨fun h => ⟨false,h⟩,fun ⟨_,h⟩ => h⟩

private theorem bare_read (i : ℕ) : PatternSpec (.read i : E) (fun ρ (_ : Unit) => ρ i)
    (fun ρ _ => ρ) := by
  intro ρ w τ
  have h := readOnly_ref (q := 5) i ρ w τ
  change Produces (.read i) ρ w τ ↔ w=ρ i ∧ τ=ρ at h
  simpa using h

structure CheckWitness where
  before : List Letter
  leftPad : List Bool
  leftBit : Bool
  rightBit : Bool
  rightPad : List Bool
  afterPart : List Letter

def CheckWitness.capture (v : CheckWitness) (m : CheckMode) (old : W) : W :=
  chosenBit m.forceLeft v.leftBit :: (old ++ [chosenBit m.forceRight v.rightBit])

def CheckWitness.word (v : CheckWitness) (m : CheckMode) (old : W) : W :=
  letters v.before ++ 2 :: (Triangle.bitWord v.leftPad ++ v.capture m old ++
    Triangle.bitWord v.rightPad ++ 2 :: (letters v.afterPart ++ [4]))

/-- Each row check adds one bit on either side of the previous value. The
chosen zero guard constrains precisely the left or right added bit. -/
theorem check_spec (i : ℕ) (m : CheckMode) : PatternSpec (check i m)
    (fun ρ (v : CheckWitness) => v.word m (ρ i))
    (fun ρ v => Function.update ρ i (v.capture m (ρ i))) := by
  let inner := PatternSpec.capture (PatternSpec.seq (guarded_spec m.forceLeft)
    (PatternSpec.seq (bare_read i) (PatternSpec.seq (guarded_spec m.forceRight) end_spec))) i
  let tail := PatternSpec.seq Triangle.bits_spec (leading (PatternSpec.seq skip_spec (leading end_spec 4)) 2)
  let full := PatternSpec.seq skip_spec (leading (PatternSpec.seq Triangle.bits_spec (PatternSpec.seq inner tail)) 2)
  let pack := fun v : CheckWitness =>
    (v.before,(v.leftPad,((v.leftBit,((),(v.rightBit,()))),(v.rightPad,(v.afterPart,())))))
  have onto : Function.Surjective pack := by
    rintro ⟨pre,⟨l,⟨⟨a,u,b,z⟩,r,post,t⟩⟩⟩
    exact ⟨⟨pre,l,a,b,r,post⟩,by cases u; cases z; cases t; rfl⟩
  have h := full.reindex pack onto
  cases m <;> simpa [check,seqs,guardBit,bits,bit,Triangle.bits,CheckMode.forceLeft,CheckMode.forceRight,
    pack,CheckWitness.word,CheckWitness.capture,List.append_assoc] using h

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

abbrev Rows := List (List Bool)

def side (vs : Rows) : W := 2::Triangle.fieldsWord vs
def arena (left right : Rows) : W := (side left).reverse ++ 3 :: (side right ++ [4])

def fieldLetters (vs : Rows) : List Letter := vs.flatMap fun x => x.map some++[none]
def sideLetters (vs : Rows) : List Letter := none::fieldLetters vs

theorem field_letters (vs : Rows) : letters (fieldLetters vs)=Triangle.fieldsWord vs := by
  simp [letters,fieldLetters,Triangle.fieldsWord,Triangle.fieldWord,Triangle.bitWord,List.map_flatMap,List.map_map,
    Function.comp_def,letterCode] <;> rfl

theorem side_letters (vs : Rows) : letters (sideLetters vs)=side vs := by
  change 2::letters (fieldLetters vs)=2::Triangle.fieldsWord vs
  rw [field_letters]

theorem letter_reverse (xs : List Letter) : letters xs.reverse=(letters xs).reverse := by simp [letters]

theorem side_small (vs : Rows) (v : Fin 5) (h : v∈side vs) : v.val<3 := by
  rw [←side_letters] at h; exact letters_lt _ _ h

theorem bit_not_marker (v : List Bool) : (2 : Fin 5)∉Triangle.bitWord v := by
  intro h; obtain ⟨a,_,ha⟩ := List.mem_map.mp h; cases a <;> contradiction

private theorem strip_bits {x y pre post : W} (free : (2 : Fin 5)∉x) (eq : x++y=pre++2::post) :
    ∃ r, pre=x++r ∧ y=r++2::post := by
  induction x generalizing pre with
  | nil => exact ⟨pre,rfl,eq⟩
  | cons a x ih =>
    cases pre with
    | nil =>
      have same := (List.cons.inj eq).1
      exact (free (same ▸ List.Mem.head _)).elim
    | cons b pre =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨r,hr,hy⟩ := ih (fun hh => free (.tail _ hh)) tail
      exact ⟨r,congrArg (List.cons a) hr,hy⟩

private theorem fields_cut (vs : Rows) {pre post : W} (eq : Triangle.fieldsWord vs=pre++2::post) :
    ∃ before v after, vs=before++v::after ∧ pre=Triangle.fieldsWord before++Triangle.bitWord v ∧
      post=Triangle.fieldsWord after := by
  induction vs generalizing pre with
  | nil => simp [Triangle.fieldsWord] at eq
  | cons v vs ih =>
    have h : Triangle.bitWord v ++ (2::Triangle.fieldsWord vs)=pre++2::post := by
      simpa [Triangle.fieldsWord,Triangle.fieldWord,List.append_assoc] using eq
    obtain ⟨r,rfl,tail⟩ := strip_bits (bit_not_marker v) h
    cases r with
    | nil =>
      have endEq := (List.cons.inj tail).2
      exact ⟨[],v,vs,rfl,by simp [Triangle.fieldsWord],endEq.symm⟩
    | cons b r =>
      obtain ⟨rfl,rest⟩ := List.cons.inj tail
      obtain ⟨before,w,after,rows,pre',post'⟩ := ih rest
      refine ⟨v::before,w,after,congrArg (List.cons v) rows,?_,post'⟩
      simp [pre',Triangle.fieldsWord,Triangle.fieldWord,List.append_assoc]

/-- Every separator cut of a pivot side occurs between two entire vectors.
The terminal separator is included as a possible cut until a coordinate
test requires a further bit. -/
theorem side_cut (vs : Rows) {pre post : W} (eq : side vs=pre++2::post) :
    ∃ before after, vs=before++after ∧ pre++[2]=side before ∧ post=Triangle.fieldsWord after := by
  cases pre with
  | nil => exact ⟨[],vs,rfl,rfl,(List.cons.inj eq).2.symm⟩
  | cons b pre =>
    obtain ⟨rfl,rest⟩ := List.cons.inj eq
    obtain ⟨prior,v,after,hrows,hpre,hpost⟩ := fields_cut vs rest
    refine ⟨prior++[v],after,by simpa [List.append_assoc] using hrows,?_,hpost⟩
    simp [hpre,side,Triangle.fieldsWord,Triangle.fieldWord,List.append_assoc]

theorem side_append (before after : Rows) : side (before++after)=side before++Triangle.fieldsWord after := by
  simp [side,Triangle.fieldsWord]

def saved (left right : Rows) (v w : List Bool) (j : ℕ) : W :=
  atCoordinate 3 (side left).reverse (side right) (Triangle.bitWord v) (Triangle.bitWord w) j

/-- The stored word always crosses the pivot. The left suffix and right
prefix on either side are fixed by the two choices and the coordinate. -/
theorem saved_next (left right : Rows) (v w : List Bool) (j : ℕ) (hv : j<v.length) (hw : j<w.length) :
    saved left right v w (j+1)=[Triangle.bitLetter v[j]]++saved left right v w j++[Triangle.bitLetter w[j]] := by
  simpa only [saved,Triangle.bitWord,List.getElem_map] using next_coordinate (3:Fin 5) (side left).reverse (side right)
    (Triangle.bitWord v) (Triangle.bitWord w) j (by simpa [Triangle.bitWord] using hv) (by simpa [Triangle.bitWord] using hw)

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

def centre (l r : Rows) : W := window 3 (side l).reverse (side r)

theorem side_last (vs : Rows) : ∃ l : List Letter, side vs=letters l++[2] := by
  induction vs using List.reverseRecOn with
  | nil => exact ⟨[],rfl⟩
  | append_singleton xs v _ =>
    refine ⟨sideLetters xs++v.map some,?_⟩
    rw [side_append]
    simp [letters,Triangle.fieldsWord,Triangle.fieldWord,Triangle.bitWord,
      List.map_map,Function.comp_def,letterCode,←side_letters]

theorem pivot_free (vs : Rows) : (3 : Fin 5)∉side vs := by
  intro h; have := side_small vs _ h; contradiction

theorem wild_no (xs : List Letter) (c : Fin 5) (h : 3≤c.val) : c∉letters xs := by
  intro ha; have := letters_lt xs c ha; omega

theorem guess_arena (i : ℕ) (A B : Rows) (ρ σ : Store) :
    Produces (guess i) ρ (arena A B) σ ↔
      ∃ L A' R B', A=L++A' ∧ B=R++B' ∧ σ=Function.update ρ i (centre L R) := by
  rw [guess_spec]
  constructor
  · rintro ⟨w,heq,hstore⟩
    let p := letters w.before
    let l := letters w.left
    let r := letters w.right
    let s := letters w.afterPart
    have no : (3:Fin 5)∉p++2::l := by
      have hp := wild_no w.before 3 (by decide)
      have hl := wild_no w.left 3 (by decide)
      simp [p,l,hp,hl]
    have eq : ((side A).reverse++3::side B)++[4]=((p++2::l)++3::(r++2::s))++[4] := by
      simpa only [arena,GuessWitness.word,GuessWitness.capture,p,l,r,s,List.append_assoc,List.cons_append,List.nil_append] using heq
    obtain ⟨left,right⟩ := split_at_pivot (3:Fin 5) (by simpa using pivot_free A) no (List.append_cancel_right eq)
    have inv := congrArg List.reverse left
    simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at inv
    obtain ⟨L,A',lA,lleft,_⟩ := side_cut A inv
    obtain ⟨R,B',rB,rright,_⟩ := side_cut B right
    refine ⟨L,A',R,B',lA,rB,hstore.trans ?_⟩
    apply congrArg (Function.update ρ i)
    have lr := congrArg List.reverse lleft
    simp only [List.reverse_append,List.reverse_singleton,List.reverse_reverse,List.singleton_append] at lr
    change 2::(l++3::(r++[2]))=window 3 (side L).reverse (side R)
    rw [←lr,←rright]; rfl
  · rintro ⟨L,A',R,B',rfl,rfl,rfl⟩
    obtain ⟨l,hl⟩ := side_last L
    obtain ⟨r,hr⟩ := side_last R
    let w : GuessWitness := ⟨(fieldLetters A').reverse,l.reverse,r,fieldLetters B'⟩
    have cap : w.capture=centre L R := by
      simp [w,GuessWitness.capture,centre,window,hl,hr,letter_reverse,List.append_assoc]
    refine ⟨w,?_,congrArg (Function.update ρ i) cap.symm⟩
    simp [arena,GuessWitness.word,cap,w,centre,window,side_append,letter_reverse,field_letters,List.append_assoc]

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

def FitsMode (m : CheckMode) (a b : Bool) : Prop :=
  (m.forceLeft=true → a=false) ∧ (m.forceRight=true → b=false)

def canonical (ta tb : Rows) (v w : List Bool) (j : ℕ) (hv : j<v.length) (hw : j<w.length) : CheckWitness :=
  ⟨(fieldLetters ta).reverse,(v.drop (j+1)).reverse,v[j],w[j],w.drop (j+1),fieldLetters tb⟩

def CheckWitness.pre (x : CheckWitness) : W := letters x.before++2::Triangle.bitWord x.leftPad
def CheckWitness.post (x : CheckWitness) : W := Triangle.bitWord x.rightPad++2::(letters x.afterPart++[4])

theorem CheckWitness.view (x : CheckWitness) (m : CheckMode) (old : W) :
    x.word m old=(x.pre++[chosenBit m.forceLeft x.leftBit])++old++chosenBit m.forceRight x.rightBit::x.post := by
  simp [CheckWitness.word,CheckWitness.pre,CheckWitness.post,CheckWitness.capture,List.append_assoc]

theorem bits_small (v : List Bool) (x : Fin 5) (h : x∈Triangle.bitWord v) : x.val<2 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; cases b <;> decide

theorem CheckWitness.prefix_free (x : CheckWitness) : (3:Fin 5)∉x.pre := by
  have h := wild_no x.before 3 (by decide)
  have hh : (3:Fin 5)∉Triangle.bitWord x.leftPad := fun he => by have := bits_small _ _ he; contradiction
  simp [CheckWitness.pre,h,hh]

private theorem bit_split (v : List Bool) (j : ℕ) (hv : j<v.length) :
    (Triangle.bitWord v).take j++Triangle.bitLetter v[j]::Triangle.bitWord (v.drop (j+1))=Triangle.bitWord v := by
  have hh := congrArg (List.map Triangle.bitLetter) (List.getElem_cons_drop hv)
  simp only [List.map_cons,List.map_drop] at hh
  simpa only [Triangle.bitWord,List.map_drop,hh,List.take_append_drop]

theorem side_vector (L A : Rows) (v : List Bool) (j : ℕ) (hv : j<v.length) :
    side (L++v::A) = (side L++(Triangle.bitWord v).take j)++
      Triangle.bitLetter v[j]::(Triangle.bitWord (v.drop (j+1))++2::Triangle.fieldsWord A) := by
  calc
    side (L++v::A) = side L++(Triangle.bitWord v++2::Triangle.fieldsWord A) := by
      simp [side_append,Triangle.fieldsWord,Triangle.fieldWord,List.append_assoc]
    _ = _ := by conv_lhs => rw [←bit_split v j hv]; simp only [List.append_assoc,List.cons_append]
                simp only [List.append_assoc]

private theorem canonical_word (L R A B : Rows) (v w : List Bool) (j : ℕ) (hv : j<v.length) (hw : j<w.length) :
    (canonical A B v w j hv hw).word .eitherBit (saved L R v w j)=arena (L++v::A) (R++w::B) := by
  rw [arena,side_vector L A v j hv,side_vector R B w j hw]
  simp [canonical,GuessWitness.capture,CheckWitness.word,CheckWitness.capture,chosenBit,CheckMode.forceLeft,CheckMode.forceRight,
    saved,atCoordinate,window,letter_reverse,field_letters,Triangle.bitWord,List.map_reverse,List.reverse_append,List.append_assoc]

private theorem chosen_iff (forced value actual : Bool) :
    chosenBit forced value=Triangle.bitLetter actual → (forced=true → actual=false) := by
  cases forced <;> cases value <;> cases actual <;> decide

private theorem chosen_self {forced b : Bool} (h : forced=true → b=false) : chosenBit forced b=Triangle.bitLetter b := by
  cases forced <;> cases b <;> simp_all [chosenBit]

private theorem not_pivot (f b : Bool) : (3:Fin 5)≠chosenBit f b := by cases f <;> cases b <;> decide

/-- A coordinate check on a known pair reads exactly the two adjacent bits,
enforces the requested zero, and advances the capture one coordinate. -/
theorem check_arena (i : ℕ) (m : CheckMode) (L R A B : Rows) (v w : List Bool) (j : ℕ)
    (hv : j<v.length) (hw : j<w.length) (ρ σ : Store) (old : ρ i=saved L R v w j) :
    Produces (check i m) ρ (arena (L++v::A) (R++w::B)) σ ↔ FitsMode m v[j] w[j] ∧
      σ=Function.update ρ i (saved L R v w (j+1)) := by
  let can := canonical A B v w j hv hw
  have full := canonical_word L R A B v w j hv hw
  have leftFree : (3:Fin 5)∉((Triangle.bitWord v).take j).reverse++(side L).reverse := by
    simp only [List.mem_append,List.mem_reverse,not_or]
    exact ⟨fun h => by have := bits_small v 3 (List.mem_of_mem_take h); contradiction,pivot_free L⟩
  rw [check_spec]
  dsimp only
  rw [old]
  constructor
  · rintro ⟨x,eq,hσ⟩
    have both := eq.symm.trans full.symm
    rw [CheckWitness.view,CheckWitness.view] at both
    obtain ⟨ha,hb⟩ := neighbors_of_saved 3 _ _ _ _ _ _ x.pre x.post can.pre can.post leftFree
      x.prefix_free can.prefix_free (not_pivot m.forceLeft x.leftBit) (not_pivot CheckMode.eitherBit.forceLeft can.leftBit) both
    change chosenBit m.forceLeft x.leftBit=Triangle.bitLetter v[j] at ha
    change chosenBit m.forceRight x.rightBit=Triangle.bitLetter w[j] at hb
    refine ⟨⟨chosen_iff _ _ _ ha,chosen_iff _ _ _ hb⟩,hσ.trans ?_⟩
    apply congrArg (Function.update ρ i)
    simp [CheckWitness.capture,saved_next _ _ _ _ _ hv hw,ha,hb]
  · rintro ⟨mode,rfl⟩
    have ha := chosen_self mode.1
    have hb := chosen_self mode.2
    refine ⟨can,?_,?_⟩
    · rw [←full]
      unfold CheckWitness.word CheckWitness.capture
      have l : chosenBit m.forceLeft can.leftBit=Triangle.bitLetter v[j] := ha
      have r : chosenBit m.forceRight can.rightBit=Triangle.bitLetter w[j] := hb
      rw [l,r]; rfl
    · apply congrArg (Function.update ρ i)
      simp [can,canonical,CheckWitness.capture,ha,hb,saved_next _ _ _ _ _ hv hw]

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

def Framed (w : W) : Prop := ∃ pre : W, (4:Fin 5)∉pre ∧ w=pre++[4]
def SafeStore (ρ : Store) := ∀ i, (4:Fin 5)∉ρ i

theorem SafeStore.put {ρ : Store} (h : SafeStore ρ) (i : ℕ) (w : W) (ok : (4:Fin 5)∉w) :
    SafeStore (Function.update ρ i w) := by
  intro j; by_cases eq : j=i
  · simpa [eq] using ok
  · simpa [Function.update_of_ne eq] using h j

theorem arena_frame (A B : Rows) : Framed (arena A B) := by
  have left : (4:Fin 5)∉side A := fun hh => by have := side_small A _ hh; contradiction
  have right : (4:Fin 5)∉side B := fun hh => by have := side_small B _ hh; contradiction
  exact ⟨(side A).reverse++3::side B,by simp [left,right],by simp [arena,List.append_assoc]⟩

theorem Framed.unique {x y a b : W} (fx : Framed x) (fy : Framed y) (h : x++a=y++b) : x=y ∧ a=b := by
  obtain ⟨p,hp,rfl⟩ := fx; obtain ⟨q,hq,rfl⟩ := fy
  have both := split_at_pivot (4:Fin 5) hp hq (show p++4::a=q++4::b by simpa [List.append_assoc] using h)
  exact ⟨congrArg (·++[4]) both.1,both.2⟩

theorem Framed.flatten_injective {xs ys : List W} (hx : ∀ x∈xs, Framed x) (hy : ∀ y∈ys, Framed y)
    (eq : xs.flatten=ys.flatten) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => obtain ⟨p,_,rfl⟩ := hy y (.head _); simp at eq
  | cons x xs ih =>
    cases ys with
    | nil => obtain ⟨p,_,rfl⟩ := hx x (.head _); simp at eq
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := (hx x (.head _)).unique (hy y (.head _)) eq
      exact congrArg (List.cons x) (ih (fun z hz => hx z (.tail _ hz)) (fun z hz => hy z (.tail _ hz)) tail)

def RowStep (e : E) : Prop := ∀ ρ w σ, SafeStore ρ → Produces e ρ w σ → Framed w ∧ SafeStore σ

theorem guess_row (i : ℕ) : RowStep (guess i) := by
  intro ρ w σ safe run
  obtain ⟨t,rfl,rfl⟩ := (guess_spec i _ _ _).mp run
  have free (xs : List Letter) : (4:Fin 5)∉letters xs := wild_no xs 4 (by decide)
  have cap : (4:Fin 5)∉t.capture := by simp [GuessWitness.capture,free]
  exact ⟨⟨_,by simpa using And.intro (free t.before) (And.intro cap (free t.afterPart)),rfl⟩,safe.put i _ cap⟩

theorem check_row (i : ℕ) (m : CheckMode) : RowStep (check i m) := by
  intro ρ w σ safe run
  obtain ⟨t,rfl,rfl⟩ := (check_spec i m _ _ _).mp run
  have bitfree (v : List Bool) : (4:Fin 5)∉Triangle.bitWord v := by
    intro h; obtain ⟨b,_,eq⟩ := List.mem_map.mp h; cases b <;> contradiction
  have chosen (f b : Bool) : (4:Fin 5)≠chosenBit f b := by cases f <;> cases b <;> decide
  have free (xs : List Letter) : (4:Fin 5)∉letters xs := wild_no xs 4 (by decide)
  have cap : (4:Fin 5)∉t.capture m (ρ i) := by simp [CheckWitness.capture,safe i,chosen]
  refine ⟨⟨letters t.before++2::(Triangle.bitWord t.leftPad++t.capture m (ρ i)++Triangle.bitWord t.rightPad++2::letters t.afterPart),?_,?_⟩,
    safe.put i _ cap⟩
  · simp [free,cap,bitfree]
  · simp [CheckWitness.word,List.append_assoc]

theorem produces_alt (e f : E) (ρ σ : Store) (w : W) :
    Produces (.alt e f) ρ w σ ↔ Produces e ρ w σ ∨ Produces f ρ w σ := by
  constructor
  · rintro ⟨c,h⟩; rcases run_alt_iff.mp h with h|h
    · exact Or.inl ⟨c,h⟩
    · exact Or.inr ⟨c,h⟩
  · rintro (⟨n,h⟩|⟨n,h⟩)
    · exact ⟨n,.left h⟩
    · exact ⟨n,.right h⟩

theorem pair_row (a i : ℕ) : RowStep (checkPair a i) := by
  unfold checkPair; split
  · intro ρ w σ safe h; rcases (produces_alt ..).mp h with hh|hh <;> exact check_row i _ _ _ _ safe hh
  · exact check_row i .eitherBit 

inductive RowRuns : List E → Store → List W → Store → Prop where
  | nil (ρ : Store) : RowRuns [] ρ [] ρ
  | cons {e es ρ σ τ w ws} : Produces e ρ w σ → RowRuns es σ ws τ → RowRuns (e::es) ρ (w::ws) τ

theorem RowRuns.flatten {es us ρ σ} (h : RowRuns es ρ us σ) : Produces (seqs es) ρ us.flatten σ := by
  induction h with
  | nil => exact ⟨0,.eps _⟩
  | cons head tail ih => exact produces_seq.mpr ⟨_,_,_,head,ih,rfl⟩

theorem RowRuns.size {es us ρ σ} (h : RowRuns es ρ us σ) : es.length=us.length := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]

theorem decompose_rows {es : List E} {ρ τ : Store} {u : W} (h : Produces (seqs es) ρ u τ)
    (each : ∀ e∈es, RowStep e) (safe : SafeStore ρ) :
    ∃ us, RowRuns es ρ us τ ∧ u=us.flatten ∧ (∀ w∈us, Framed w) ∧ SafeStore τ := by
  induction es generalizing ρ u with
  | nil =>
    obtain ⟨k,r⟩ := h; cases r
    exact ⟨[],.nil _,rfl,by simp,safe⟩
  | cons e es ih =>
    obtain ⟨a,b,σ,ha,hb,rfl⟩ := produces_seq.mp h
    obtain ⟨frame,mid⟩ := each e (.head _) _ _ _ safe ha
    obtain ⟨ws,path,rfl,fr,last⟩ := ih hb (fun f hf => each f (.tail _ hf)) mid
    exact ⟨a::ws,.cons ha path,rfl,fun w hw => (List.mem_cons.mp hw).elim (fun eq => eq ▸ frame) (fr w),last⟩

theorem alternatives (es : List E) (ρ σ : Store) (w : W) : Produces (alts es) ρ w σ ↔ ∃ e∈es, Produces e ρ w σ := by
  induction es with
  | nil =>
    constructor
    · rintro ⟨_,h⟩; cases h
    · simp
  | cons e es ih =>
    rw [alts,produces_alt,ih]
    simp

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

/-- A row instruction inspects and overwrites a single saved word. -/
def CellRule (e : E) (i : ℕ) (act : W → W → W → Prop) :=
  ∀ ρ w σ, Produces e ρ w σ ↔ ∃ z, act w (ρ i) z ∧ σ=Function.update ρ i z

def GuessAction (w _old out : W) : Prop := ∃ a : GuessWitness, w=a.word ∧ out=a.capture
def CheckAction (m : CheckMode) (w old out : W) : Prop :=
  ∃ x : CheckWitness, w=x.word m old ∧ out=x.capture m old

theorem guess_rule (i : ℕ) : CellRule (guess i) i GuessAction := by
  intro ρ w σ; rw [guess_spec]; dsimp only
  constructor
  · rintro ⟨x,rfl,rfl⟩; exact ⟨_,⟨x,rfl,rfl⟩,rfl⟩
  · rintro ⟨z,⟨x,rfl,rfl⟩,rfl⟩; exact ⟨x,rfl,rfl⟩

theorem check_rule (i : ℕ) (m : CheckMode) : CellRule (check i m) i (CheckAction m) := by
  intro ρ w σ; rw [check_spec]; dsimp only
  constructor
  · rintro ⟨x,rfl,rfl⟩; exact ⟨_,⟨x,rfl,rfl⟩,rfl⟩
  · rintro ⟨z,⟨x,rfl,rfl⟩,rfl⟩; exact ⟨x,rfl,rfl⟩

def PairAction (sel i : ℕ) (w old out : W) :=
  if sel=i then CheckAction .leftZero w old out ∨ CheckAction .rightZero w old out else CheckAction .eitherBit w old out

theorem pair_rule (sel i : ℕ) : CellRule (checkPair sel i) i (PairAction sel i) := by
  intro ρ w σ
  by_cases eq : sel=i
  · rw [checkPair,if_pos eq,produces_alt,check_rule,check_rule]
    simp only [PairAction,if_pos eq]
    constructor
    · rintro (⟨z,h,hu⟩|⟨z,h,hu⟩)
      · exact ⟨z,Or.inl h,hu⟩
      · exact ⟨z,Or.inr h,hu⟩
    · rintro ⟨z,(h|h),eq'⟩
      · exact Or.inl ⟨z,h,eq'⟩
      · exact Or.inr ⟨z,h,eq'⟩
  · simpa only [checkPair,PairAction,if_neg eq] using check_rule i .eitherBit ρ w σ

def batchIds (bs : List (ℕ × W)) := bs.map Prod.fst

/-- Distinct cell indices make a scan equivalent to its independent
per-cell actions, with every other cell unchanged. -/
theorem batch_rule (f : ℕ → E) (act : ℕ → W → W → W → Prop) (rule : ∀ i, CellRule (f i) i (act i))
    (bs : List (ℕ×W)) (fresh : (batchIds bs).Nodup) (ρ τ : Store) :
    RowRuns (bs.map (fun b => f b.1)) ρ (bs.map Prod.snd) τ ↔
      (∀ i w, (i,w)∈bs → act i w (ρ i) (τ i)) ∧
      (∀ i, i∉batchIds bs → τ i=ρ i) := by
  induction bs generalizing ρ with
  | nil =>
    constructor
    · intro h; cases h; simp
    · rintro ⟨_,h⟩
      have eq : τ=ρ := funext (fun j => h j (by simp [batchIds]))
      rw [eq]; exact .nil _
  | cons b bs ih =>
    obtain ⟨i,w⟩ := b
    obtain ⟨absent,fresh'⟩ := List.nodup_cons.mp fresh
    have ne {j : ℕ} {v : W} (mem : (j,v)∈bs) : j≠i := by
      rintro rfl; exact absent (List.mem_map.mpr ⟨(j,v),mem,rfl⟩)
    constructor
    · intro path
      cases path with
      | cons head tail =>
        obtain ⟨z,hz,rfl⟩ := (rule i _ _ _).mp head
        obtain ⟨rest,other⟩ := (ih fresh' _).mp tail
        have val : τ i=z := by simpa using other i absent
        constructor
        · intro j v mem
          rcases List.mem_cons.mp mem with eq|mem
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
            simpa [val] using hz
          · simpa [Function.update_of_ne (ne mem)] using rest j v mem
        · intro j hj
          have hx : j≠i ∧ j∉batchIds bs := by simpa [batchIds] using hj
          simpa [Function.update_of_ne hx.1] using other j hx.2
    · rintro ⟨all,others⟩
      let σ := Function.update ρ i (τ i)
      apply RowRuns.cons ((rule i ρ w σ).mpr ⟨τ i,all i w (.head _),rfl⟩)
      apply (ih fresh' σ).mpr
      constructor
      · intro j v mem
        simpa [σ,Function.update_of_ne (ne mem)] using all j v (.tail _ mem)
      · intro j hj
        by_cases eq : j=i
        · simp [σ,eq]
        · simpa [σ,Function.update_of_ne eq] using others j (by simpa [batchIds,eq] using hj)

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

private theorem update_inj (ρ : Store) (i : ℕ) {a b : W} :
    Function.update ρ i a=Function.update ρ i b ↔ a=b := by
  constructor
  · intro eq; simpa using congrFun eq i
  · rintro rfl; rfl

theorem CellRule.at_cell {i : ℕ} {e : E} {act : W → W → W → Prop} (rule : CellRule e i act) (w x y : W) :
    act w x y ↔ Produces e (fun _ => x) w (Function.update (fun _ => x) i y) := by
  rw [rule]
  constructor
  · intro h; exact ⟨y,h,rfl⟩
  · rintro ⟨z,h,equal⟩; obtain rfl := (update_inj _ _).mp equal; exact h

theorem guess_action_arena (A B : Rows) (old out : W) :
    GuessAction (arena A B) old out ↔
      ∃ L ta R tb, A=L++ta ∧ B=R++tb ∧ out=centre L R := by
  rw [(guess_rule 0).at_cell,guess_arena]
  simp only [update_inj]

theorem check_action_arena (m : CheckMode) (L R A B : Rows) (v w : List Bool) (j : ℕ)
    (hv : j<v.length) (hw : j<w.length) (z : W) :
    CheckAction m (arena (L++v::A) (R++w::B)) (saved L R v w j) z ↔
      FitsMode m v[j] w[j] ∧ z=saved L R v w (j+1) := by
  rw [(check_rule 0 m).at_cell,check_arena 0 m L R A B v w j hv hw _ _ rfl,update_inj]

/-- At the first check, a cut beyond the last vector on either side fails:
the machine must read one more bit on both sides of the old capture. -/
theorem check_has_vectors (m : CheckMode) (L R A B : Rows) {z : W}
    (h : CheckAction m (arena (L++A) (R++B)) (centre L R) z) : A≠[] ∧ B≠[] := by
  obtain ⟨x,eq,_⟩ := h
  rw [CheckWitness.view] at eq
  let a := chosenBit m.forceLeft x.leftBit
  let b := chosenBit m.forceRight x.rightBit
  have noBit (f t : Bool) : (3:Fin 5)≠chosenBit f t := by cases f <;> cases t <;> decide
  have no : (3:Fin 5)∉(x.pre++[a])++(side L).reverse := by
    simp [a,x.prefix_free,pivot_free,noBit]
  have full : (side (L++A)).reverse++3::(side (R++B)++[4])=
      ((x.pre++[a])++(side L).reverse)++3::(side R++b::x.post) := by
    simpa [arena,centre,window,a,b,List.append_assoc] using eq
  obtain ⟨hl,hr⟩ := split_at_pivot 3 (by simpa using pivot_free (L++A)) no full
  constructor
  · rintro rfl
    have len := congrArg List.length hl
    simp only [List.append_nil,List.length_append,List.length_reverse,List.length_singleton] at len
    omega
  · rintro rfl
    have len := congrArg List.length hr
    simp only [List.append_nil,List.length_append,List.length_singleton,List.length_cons,CheckWitness.post,
      List.length_append,List.length_cons,List.length_singleton] at len
    omega

theorem pair_has_vectors (sel i : ℕ) (L R A B : Rows) {z : W}
    (h : PairAction sel i (arena (L++A) (R++B)) (centre L R) z) : A≠[] ∧ B≠[] := by
  unfold PairAction at h
  split at h
  · rcases h with h|h <;> exact check_has_vectors _ _ _ _ _ h
  · exact check_has_vectors _ _ _ _ _ h

theorem pair_coordinate (sel i : ℕ) (L R A B : Rows) (v w : List Bool) (j : ℕ)
    (hv : j<v.length) (hw : j<w.length) (z : W) :
    PairAction sel i (arena (L++v::A) (R++w::B)) (saved L R v w j) z ↔
      (sel=i → v[j]=false ∨ w[j]=false) ∧ z=saved L R v w (j+1) := by
  unfold PairAction
  by_cases eq : sel=i
  · rw [if_pos eq,check_action_arena _ _ _ _ _ _ _ _ hv hw,check_action_arena _ _ _ _ _ _ _ _ hv hw]
    simp [eq,FitsMode,CheckMode.forceLeft,CheckMode.forceRight]
    tauto
  · rw [if_neg eq,check_action_arena _ _ _ _ _ _ _ _ hv hw]
    simp [eq,FitsMode,CheckMode.forceLeft,CheckMode.forceRight]

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

inductive RoundPath (k : ℕ) : Store → List (List W) → Store → Prop where
  | nil (ρ : Store) : RoundPath k ρ [] ρ
  | cons {ρ σ τ ws rest} (sel : ℕ) (bound : sel<k)
      (once : RowRuns ((List.range k).map (checkPair sel)) ρ ws σ)
      (later : RoundPath k σ rest τ) : RoundPath k ρ (ws::rest) τ

theorem RoundPath.width {k : ℕ} {ρ τ rs} (p : RoundPath k ρ rs τ) :
    ∀ row∈rs, row.length=k := by
  induction p with
  | nil => simp
  | cons sel bound step _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl|rest
    · simpa using step.size.symm
    · exact ih row rest

theorem RoundPath.flatten {k : ℕ} {ρ τ rs} (p : RoundPath k ρ rs τ) :
    Produces (.star (roundPattern k)) ρ rs.flatten.flatten τ := by
  induction p with
  | nil => exact ⟨0,.starZero ..⟩
  | cons sel bound once later ih =>
    have row := (alternatives _ _ _ _).mpr
      ⟨checkLayer k sel,List.mem_map.mpr ⟨sel,List.mem_range.mpr bound,rfl⟩,once.flatten⟩
    obtain ⟨c,head⟩ := row
    obtain ⟨d,tail⟩ := ih
    refine ⟨c+d,?_⟩
    simpa only [roundPattern,List.flatten_cons,List.flatten_append] using Run.starStep head tail

theorem parse_rounds {k : ℕ} {ρ τ : Store} {w : W} (h : Produces (.star (roundPattern k)) ρ w τ)
    (ok : SafeStore ρ) :
    ∃ rs, RoundPath k ρ rs τ ∧ w=rs.flatten.flatten ∧ (∀ v∈rs.flatten, Framed v) ∧ SafeStore τ := by
  obtain ⟨c,run⟩ := h
  have hi := run_star_iff.mp run
  clear run
  induction hi with
  | nil => exact ⟨[],.nil _,rfl,by simp,ok⟩
  | @cons ρ σ τ u v i j head tail ih =>
    obtain ⟨e,mem,part⟩ := (alternatives _ _ _ _).mp (show Produces (roundPattern k) ρ u σ from ⟨i,head⟩)
    obtain ⟨sel,hs,rfl⟩ := List.mem_map.mp mem
    have well : ∀ e∈(List.range k).map (checkPair sel), RowStep e := by
      rintro _ he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; exact pair_row sel i 
    obtain ⟨ws,once,rfl,frames,safe⟩ := decompose_rows part well ok
    obtain ⟨rest,later,rfl,valid,last⟩ := ih safe
    refine ⟨ws::rest,.cons sel (List.mem_range.mp hs) once later,by simp,?_,last⟩
    intro z hz; rcases List.mem_append.mp hz with h₁|h₂
    · exact frames z h₁
    · exact valid z h₂

theorem uniform_segments {α : Type} (table : List α) (positive : 0<table.length)
    (rs : List (List α)) (d : ℕ) (width : ∀ s∈rs, s.length=table.length)
    (same : rs.flatten=(List.replicate d table).flatten) : rs=List.replicate d table := by
  induction rs generalizing d with
  | nil =>
    cases d with
    | zero => rfl
    | succ d => have eq := congrArg List.length same; simp [List.replicate_succ] at eq; omega
  | cons s rs ih =>
    have len := width s (.head _)
    cases d with
    | zero =>
      change s++rs.flatten=[] at same
      have eq := congrArg List.length same
      simp only [List.length_append,List.length_nil] at eq; omega
    | succ d =>
      simp only [List.replicate_succ,List.flatten_cons] at same ⊢
      have take := congrArg (List.take table.length) same
      have t : s=table := by
        rw [show (s++rs.flatten).take table.length=s by rw [←len,List.take_left],List.take_left] at take
        exact take
      subst s
      exact congrArg (List.cons table) (ih d (fun s h => width s (.tail _ h)) (List.append_cancel_left same))

def repeatedTables (rows : List W) (d : ℕ) := (List.replicate (d+1) rows).flatten.flatten

/-- On repeated copies of the pair tables, the initial layer reads exactly
one whole copy. Each coordinate layer then reads one more entire copy. -/
theorem expression_tables (k : ℕ) (rows : List W) (d : ℕ) (hk : 0<k) (size : rows.length=k)
    (frames : ∀ v∈rows, Framed v) (ρ τ : Store) (safe : SafeStore ρ) :
    Produces (expression k) ρ (repeatedTables rows d) τ ↔
      ∃ σ, RowRuns ((List.range k).map guess) ρ rows σ ∧ RoundPath k σ (List.replicate d rows) τ := by
  constructor
  · intro run
    obtain ⟨u,v,σ,gu,go,total⟩ := produces_seq.mp run
    have good : ∀ e∈(List.range k).map guess, RowStep e := by
      rintro _ he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; exact guess_row i
    obtain ⟨first,guessRun,rfl,f1,s1⟩ := decompose_rows gu good safe
    obtain ⟨rest,rr,rfl,f2,_⟩ := parse_rounds go s1
    have parsed : (first::rest).flatten.flatten=(List.replicate (d+1) rows).flatten.flatten := by
      simpa [repeatedTables] using total.symm
    have same := Framed.flatten_injective (xs := (first::rest).flatten) (ys := (List.replicate (d+1) rows).flatten)
      (fun x hx => (List.mem_append.mp hx).elim (f1 x) (f2 x))
      (by intro x hx; obtain ⟨set,mem,hx⟩ := List.mem_flatten.mp hx; exact frames x ((List.mem_replicate.mp mem).2 ▸ hx)) parsed
    have each (s : List W) (h : s∈first::rest) : s.length=rows.length := by
      rcases List.mem_cons.mp h with rfl|h
      · simpa [size] using guessRun.size.symm
      · exact (rr.width s h).trans size.symm
    have split := uniform_segments rows (size ▸ hk) (first::rest) (d+1) each same
    rw [List.replicate_succ] at split
    obtain ⟨rfl,rfl⟩ := List.cons.inj split
    exact ⟨σ,guessRun,rr⟩
  · rintro ⟨σ,gu,rest⟩
    apply produces_seq.mpr
    exact ⟨_,_,σ,gu.flatten,rest.flatten,by simp [repeatedTables,List.replicate_succ]⟩

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

def tableRows {k : ℕ} (word : Fin k → W) := (List.finRange k).map word

theorem indexed_batch {k : ℕ} (word : Fin k → W) (f : ℕ → E) (act : ℕ → W → W → W → Prop)
    (rule : ∀ i, CellRule (f i) i (act i)) (ρ τ : Store) :
    RowRuns ((List.range k).map f) ρ (tableRows word) τ ↔
      (∀ i : Fin k, act i (word i) (ρ i) (τ i)) ∧ (∀ i, k ≤ i → τ i=ρ i) := by
  let bs := (List.finRange k).map (fun i => (i.val,word i))
  have ids : batchIds bs=List.range k := by
    apply List.ext_getElem <;> simp [bs,batchIds]
  have exprs : bs.map (fun b => f b.1)=(List.range k).map f := by
    rw [←ids]; simp [batchIds,List.map_map,Function.comp_def]
  have words : bs.map Prod.snd=tableRows word := by simp [bs,tableRows,List.map_map,Function.comp_def]
  rw [←exprs,←words,batch_rule f act rule bs (by rw [ids]; exact List.nodup_range)]
  constructor
  · rintro ⟨all,other⟩
    exact ⟨fun i => all _ _ (List.mem_map.mpr ⟨i,by simp,rfl⟩),
      fun i hi => other i (by rw [ids]; simpa using hi)⟩
  · rintro ⟨all,other⟩
    constructor
    · intro j v h; obtain ⟨i,_,h⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact all i
    · intro i hi; rw [ids] at hi; exact other i (by simpa using hi)

structure PairTable (d : ℕ) where
  left : Rows
  right : Rows
  leftWidth : ∀ v∈left, v.length=d
  rightWidth : ∀ w∈right, w.length=d

def PairTable.word {d : ℕ} (t : PairTable d) := arena t.left t.right

structure Cuts {d : ℕ} (t : PairTable d) where
  L : Rows
  ta : Rows
  R : Rows
  tb : Rows
  lhs : t.left=L++ta
  rhs : t.right=R++tb

structure Pick {d : ℕ} (t : PairTable d) where
  L : Rows
  v : List Bool
  ta : Rows
  R : Rows
  w : List Bool
  tb : Rows
  lhs : t.left=L++v::ta
  rhs : t.right=R++w::tb

theorem Pick.width {d : ℕ} {t : PairTable d} (p : Pick t) : p.v.length=d ∧ p.w.length=d :=
  ⟨t.leftWidth _ (by rw [p.lhs]; exact List.mem_append_right _ (.head _)),t.rightWidth _ (by rw [p.rhs]; exact List.mem_append_right _ (.head _))⟩

def Pick.value {d : ℕ} {t : PairTable d} (p : Pick t) (j : ℕ) := saved p.L p.R p.v p.w j
def Pick.zeroAt {d : ℕ} {t : PairTable d} (p : Pick t) (j : ℕ) :=
  p.v[j]?.getD false=false ∨ p.w[j]?.getD false=false

theorem Pick.initial {d : ℕ} {t : PairTable d} (p : Pick t) : p.value 0=centre p.L p.R := by
  simp [Pick.value,saved,atCoordinate,centre]

theorem Pick.advance {d : ℕ} {t : PairTable d} (p : Pick t) (sel i j : ℕ) (hj : j<d) (z : W) :
    PairAction sel i t.word (p.value j) z ↔ (sel=i → p.zeroAt j) ∧ z=p.value (j+1) := by
  have hv : j<p.v.length := by rw [p.width.1]; exact hj
  have hw : j<p.w.length := by rw [p.width.2]; exact hj
  change PairAction sel i (arena t.left t.right) _ _ ↔ _
  rw [p.lhs,p.rhs]
  simpa only [Pick.value,Pick.zeroAt,List.getElem?_eq_getElem hv,List.getElem?_eq_getElem hw,Option.getD_some] using
    pair_coordinate sel i p.L p.R p.ta p.tb p.v p.w j hv hw z

theorem cuts_of_guess {d : ℕ} {t : PairTable d} {x y : W} (h : GuessAction t.word x y) :
    ∃ c : Cuts t, y=centre c.L c.R := by
  obtain ⟨L,ta,R,tb,hl,hr,eq⟩ := (guess_action_arena t.left t.right x y).mp h
  exact ⟨⟨L,ta,R,tb,hl,hr⟩,eq⟩

theorem pick_of_check {d : ℕ} {t : PairTable d} (c : Cuts t) {sel i : ℕ} {z : W}
    (h : PairAction sel i t.word (centre c.L c.R) z) : ∃ p : Pick t, p.value 0=centre c.L c.R := by
  change PairAction sel i (arena t.left t.right) _ _ at h
  rw [c.lhs,c.rhs] at h
  obtain ⟨a,b⟩ := pair_has_vectors _ _ _ _ _ _ h
  cases ha : c.ta with
  | nil => exact (a ha).elim
  | cons v ta =>
    cases hb : c.tb with
    | nil => exact (b hb).elim
    | cons w tb =>
      let p : Pick t := ⟨c.L,v,ta,c.R,w,tb,by rw [c.lhs,ha],by rw [c.rhs,hb]⟩
      exact ⟨p,p.initial⟩

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp
open Lax808846Proofs.Compile
open Triangle.Machine (layout setup emit inc dec maskCode)

abbrev seq := Triangle.Machine.seqs
abbrev E := Lax808846Proofs.Imp.Expr

def positive (key : String) : Cond := .lt (.lit 0) (.var key)

/-- Read the raw coordinates in the order used by vectorCode. -/
def ingest : Com := seq [
  .read "vertices",.read "edges",.read "u",.assign "arc" (.mul (.var "edges") (.var "u")),
  .assign "rankCount" (.mul (.var "vertices") (.var "arc")),
  .while (.lt (.var "ptr") (.var "rankCount")) (seq [
    .read "a",.store "rank" (.var "ptr") (.var "a"),inc "ptr"])]

def sendBit (reversed : Bool) : Com :=
  if reversed then seq [dec "ptr",emit (.get "rank" (.var "ptr")),dec "nodes"]
  else seq [emit (.get "rank" (.var "ptr")),inc "ptr",dec "nodes"]

def sendVector (reversed : Bool) : Com := seq [
  .assign "nodes" (.var "u"),.while (positive "nodes") (sendBit reversed),emit (.lit 2),dec "b"]

def sendSide (reversed : Bool) : Com := seq [
  emit (.lit 2),.assign "b" (.var "edges"),.while (positive "b") (sendVector reversed)]

/-- In the left set the coordinate pointer runs backward across the entire
set. This reverses both the vector order and the bits within each vector.
The right set is read in its input order. -/
def sendPair : Com := seq [
  .assign "bits" (.add (.var "row") (.var "arc")),.assign "ptr" (.var "bits"),
  sendSide true,emit (.lit 3),.assign "ptr" (.var "bits"),sendSide false,
  emit (.lit 4),.assign "row" (.var "ptr")]

def copyOnce : Com := seq [
  .assign "ptr" (.lit 0),.while (.lt (.var "ptr") (.var "rankCount"))
    (seq [emit (.get "buffer" (.var "ptr")),inc "ptr"]),dec "v"]

def repeatCode : Com := seq [
  .assign "rankCount" (.var "len"),.assign "v" (.var "u"),.while (positive "v") copyOnce]

def prepare (k a : ℕ) := seq ([ingest,seq (List.replicate k sendPair),repeatCode]++maskCode a)

theorem prepare_ok (k a : ℕ) : Lax808846Proofs.Compile.Com.Ok layout (prepare k a) := by
  have pairOk : Lax808846Proofs.Compile.Com.Ok layout sendPair := by
    simp [layout,sendPair,sendSide,sendVector,sendBit,positive,seq,Triangle.Machine.seqs,inc,dec,emit,
      Lax808846Proofs.Compile.Com.Ok,Lax808846Proofs.Compile.Cond.Ok,Lax808846Proofs.Compile.condExpr,Lax808846Proofs.Compile.Expr.Ok]
  have batch (l : ℕ) : Lax808846Proofs.Compile.Com.Ok layout (seq (List.replicate l sendPair)) := by
    induction l with
    | zero => trivial
    | succ l ih => exact ⟨pairOk,ih⟩
  have other := batch k
  unfold prepare
  change Lax808846Proofs.Compile.Com.Ok layout ingest ∧ Lax808846Proofs.Compile.Com.Ok layout (seq (List.replicate k sendPair)) ∧ _
  refine ⟨?_,other,?_⟩ <;>
    simp [layout,ingest,repeatCode,copyOnce,positive,maskCode,Triangle.Machine.widthLoop,seq,Triangle.Machine.seqs,
      inc,dec,emit,Lax808846Proofs.Compile.Com.Ok,Lax808846Proofs.Compile.Cond.Ok,Lax808846Proofs.Compile.condExpr,Lax808846Proofs.Compile.Expr.Ok]

def preparationCode (k a : ℕ) := VirtualProgram.ordinary (compile layout (prepare k a) 0++setup)

def program (k a : ℕ) (p : BackreferenceMatching.Program) :=
  VirtualProgram.hostCode (preparationCode k a) (VirtualProgram.ordinary p)

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer Preserved TableArrays appendCell var_read emit_run)

inductive Scan (raw : List ℕ) : Bool → ℕ → List ℕ → ℕ → Prop where
  | nil (rev : Bool) (p : ℕ) : Scan raw rev p [] p
  | forward {p v xs q} (hit : raw[p]?=some v) (tail : Scan raw false (p+1) xs q) :
      Scan raw false p (v::xs) q
  | backward {p v xs q} (hit : raw[p]?=some v) (tail : Scan raw true p xs q) :
      Scan raw true (p+1) (v::xs) q

theorem Scan.append {raw xs ys : List ℕ} {rev : Bool} {p q r : ℕ}
    (h : Scan raw rev p xs q) (e : Scan raw rev q ys r) : Scan raw rev p (xs++ys) r := by
  induction h with
  | nil => exact e
  | forward i rest ih => exact .forward i (ih e)
  | backward i rest ih => exact .backward i (ih e)

theorem Scan.split {raw xs ys : List ℕ} {rev : Bool} {p r : ℕ} (s : Scan raw rev p (xs++ys) r) :
    ∃ q, Scan raw rev p xs q ∧ Scan raw rev q ys r := by
  induction xs generalizing p with
  | nil => exact ⟨p,.nil _ _,s⟩
  | cons v xs ih =>
    cases s with
    | forward hit tail =>
      obtain ⟨q,a,b⟩ := ih tail; exact ⟨q,.forward hit a,b⟩
    | backward hit tail =>
      obtain ⟨q,a,b⟩ := ih tail; exact ⟨q,.backward hit a,b⟩

theorem Scan.reverse {raw xs : List ℕ} {p q : ℕ} (s : Scan raw false p xs q) :
    Scan raw true q xs.reverse p := by
  generalize h : false=rev at s
  induction s with
  | nil => exact .nil .. 
  | forward hit tail ih =>
    simpa only [List.reverse_cons] using (ih rfl).append (.backward hit (.nil _ _))
  | backward => contradiction

theorem scan_slice (pre xs post : List ℕ) :
    Scan (pre++xs++post) false pre.length xs (pre.length+xs.length) := by
  induction xs generalizing pre with
  | nil => simpa using Scan.nil (raw := pre++post) false pre.length
  | cons v xs ih =>
    have head : (pre++v::xs++post)[pre.length]?=some v := by simp [List.append_assoc]
    apply Scan.forward head
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using ih (pre++[v])

def OutKeys : List String := ["ptr","nodes","b","len","bits","row","v","rankCount"]

def RawAt (raw : List ℕ) (s : Env) : Prop := ∀ i, i<raw.length → (s.arrs "rank")[i]?=raw[i]?

theorem RawAt.keep {raw : List ℕ} {s t : Env} {keys : List String} (h : RawAt raw s) (frame : Preserved keys s t) :
    RawAt raw t := by intro i hi; rw [frame.arrays _ (by decide)]; exact h i hi

theorem out_keep (s : Env) (v : ℕ) : Preserved OutKeys s (appendCell s v) := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro k hk
    have ne : k≠"len" := fun eq => hk (by simp [OutKeys,eq])
    simp [Triangle.Machine.appendCell,ne]
  · intro k hk; simp [Triangle.Machine.appendCell,hk]

theorem inc_run {B : ℕ} (s : Env) (key : String) (v : ℕ) (pos : s.vars key=v) (fit : v+1<B) :
    NativeRun B (Triangle.Machine.inc key) s (s.setVar key (v+1)) 4 :=
  Lax808846Proofs.Reasoning.Run.assign (evalB_bin (op := .add) (var_read pos (by omega)) (evalB_lit (by omega : 1<B)) fit)

theorem dec_run {B : ℕ} (s : Env) (key : String) (v : ℕ) (pos : s.vars key=v+1) (fit : v+1<B) :
    NativeRun B (Triangle.Machine.dec key) s (s.setVar key v) 4 := by
  have go := Lax808846Proofs.Reasoning.Run.assign (x := key) (evalB_bin (op := .sub)
    (var_read pos fit) (evalB_lit (by omega : 1<B)) (by change v+1-1<B; omega))
  simpa only [Bop.apply_sub,Nat.add_sub_cancel,Triangle.Machine.dec,Lax808846Proofs.Imp.Expr.size] using go

theorem emit_marker (B : ℕ) (s : Env) (v : ℕ) (xs : List ℕ) (buf : Buffer B xs s)
    (small : v<B) (space : xs.length+1<B) :
    NativeRun B (Triangle.Machine.emit (.lit v)) s (appendCell s v) 8 ∧
      Buffer B (xs++[v]) (appendCell s v) ∧ Preserved OutKeys s (appendCell s v) :=
  ⟨emit_run B B s xs _ v buf (by omega) space (evalB_lit small),buf.push v (by omega),out_keep s v⟩

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal

variable {k d : ℕ} (t : Fin k → PairTable d)

def arenaRows := tableRows (fun i => (t i).word)
def Selection := (i : Fin k) → Pick (t i)
def MemAt (p : Selection t) (j : ℕ) (σ : Store) := ∀ i : Fin k, σ i=(p i).value j
def HasZero (p : Selection t) (j : ℕ) := ∃ i, (p i).zeroAt j

def writeSelection (p : Selection t) (j : ℕ) (σ : Store) : Store :=
  fun x => if h : x<k then (p ⟨x,h⟩).value j else σ x

theorem written (p : Selection t) (j : ℕ) (σ : Store) : MemAt t p j (writeSelection t p j σ) :=
  fun i => by simp [writeSelection,i.isLt]

theorem round_sound (p : Selection t) (j : ℕ) (hj : j<d) (sel : ℕ) (hs : sel<k) {ρ τ : Store}
    (atJ : MemAt t p j ρ) (r : RowRuns ((List.range k).map (checkPair sel)) ρ (arenaRows t) τ) :
    HasZero t p j ∧ MemAt t p (j+1) τ := by
  have actions := ((indexed_batch (fun i => (t i).word) (checkPair sel) (PairAction sel) (pair_rule sel) _ _).mp r).1
  have step (i : Fin k) := ((p i).advance sel i j hj (τ i)).mp (by rw [←atJ i]; exact actions i)
  exact ⟨⟨⟨sel,hs⟩,(step ⟨sel,hs⟩).1 rfl⟩,fun i => (step i).2⟩

theorem round_complete (p : Selection t) (j : ℕ) (hj : j<d) {ρ : Store} (atJ : MemAt t p j ρ)
    (zero : HasZero t p j) :
    ∃ sel<k, RowRuns ((List.range k).map (checkPair sel)) ρ (arenaRows t) (writeSelection t p (j+1) ρ) := by
  obtain ⟨sel,hsel⟩ := zero
  refine ⟨sel,sel.isLt,(indexed_batch _ _ _ (pair_rule sel) _ _).mpr ⟨?_,?_⟩⟩
  · intro i
    rw [atJ i,(written t p (j+1) ρ) i]
    apply ((p i).advance sel i j hj _).mpr
    exact ⟨fun h => (Fin.ext h : sel=i) ▸ hsel,rfl⟩
  · intro i hi; simp [writeSelection,Nat.not_lt.mpr hi]

theorem path_sound (p : Selection t) (j a : ℕ) (endAt : j+a=d) {ρ τ : Store} (start : MemAt t p j ρ)
    (path : RoundPath k ρ (List.replicate a (arenaRows t)) τ) :
    ∀ x<a, HasZero t p (j+x) := by
  induction a generalizing j ρ with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ] at path
    cases path with
    | cons sel hs first later =>
      obtain ⟨has,mid⟩ := round_sound t p j (by omega) sel hs start first
      intro x hx
      cases x with
      | zero => simpa using has
      | succ x =>
        have next := ih (j+1) (by omega) mid later x (by omega)
        convert next using 1 <;> omega

theorem path_complete (p : Selection t) (j a : ℕ) (endAt : j+a=d) {ρ : Store} (start : MemAt t p j ρ)
    (hyp : ∀ x<a, HasZero t p (j+x)) :
    ∃ τ, RoundPath k ρ (List.replicate a (arenaRows t)) τ := by
  induction a generalizing j ρ with
  | zero => exact ⟨ρ,.nil _⟩
  | succ a ih =>
    obtain ⟨sel,hs,once⟩ := round_complete t p j (by omega) start (by simpa using hyp 0 (by omega))
    obtain ⟨τ,tail⟩ := ih (j+1) (by omega) (written t p (j+1) ρ) (by
      intro x hx; have next := hyp (x+1) (by omega); convert next using 1 <;> omega)
    exact ⟨τ,by rw [List.replicate_succ]; exact .cons sel hs once tail⟩

theorem first_round {k : ℕ} {ρ τ : Store} {w : List W} {rs : List (List W)}
    (h : RoundPath k ρ (w::rs) τ) : ∃ sel<k, ∃ σ, RowRuns ((List.range k).map (checkPair sel)) ρ w σ := by
  cases h with
  | cons s hs first _ => exact ⟨s,hs,_,first⟩

theorem tables_match (hk : 0<k) (hd : 0<d) :
    Matches (expression k) (repeatedTables (arenaRows t) d) ↔ ∃ p : Selection t, ∀ j<d, HasZero t p j := by
  classical
  have safe : SafeStore (initial 5) := by intro i; simp [initial]
  have size : (arenaRows t).length=k := by simp [arenaRows,tableRows]
  have frames : ∀ v∈arenaRows t, Framed v := by
    rintro v h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact arena_frame .. 
  have rule := fun τ => expression_tables k (arenaRows t) d hk size frames (initial 5) τ safe
  constructor
  · rintro ⟨τ,n,run⟩
    obtain ⟨σ,gu,path⟩ := (rule τ).mp ⟨n,run⟩
    have initialActions := ((indexed_batch _ _ _ guess_rule _ _).mp gu).1
    have hasCut (i : Fin k) := cuts_of_guess (t := t i) (initialActions i)
    choose C hc using hasCut
    have shape : List.replicate d (arenaRows t)=arenaRows t::List.replicate (d-1) (arenaRows t) := by
      have eq (n : ℕ) (row : List W) (hn : 0<n) : List.replicate n row=row::List.replicate (n-1) row := by
        cases n with
        | zero => omega
        | succ n => simp [List.replicate_succ]
      exact eq d _ hd
    obtain ⟨sel,_,mid,once⟩ := first_round (shape ▸ path)
    have checks := ((indexed_batch _ _ _ (pair_rule sel) _ _).mp once).1
    have pick (i : Fin k) : ∃ v : Pick (t i), v.value 0=centre (C i).L (C i).R :=
      pick_of_check (C i) (by rw [←hc i]; exact checks i)
    choose P hP using pick
    refine ⟨P,?_⟩
    have atStart : MemAt t P 0 σ := fun i => (hc i).trans (hP i).symm
    simpa only [Nat.zero_add] using path_sound t P 0 d (by omega) atStart path
  · rintro ⟨p,ok⟩
    let σ := writeSelection t p 0 (initial 5)
    have init := written t p 0 (initial 5)
    have gu : RowRuns ((List.range k).map guess) (initial 5) (arenaRows t) σ := by
      apply (indexed_batch _ _ _ guess_rule _ _).mpr
      constructor
      · intro i
        apply (guess_action_arena _ _ _ _).mpr
        exact ⟨(p i).L,(p i).v::(p i).ta,(p i).R,(p i).w::(p i).tb,(p i).lhs,(p i).rhs,(init i).trans (p i).initial⟩
      · intro i hi; simp [σ,writeSelection,Nat.not_lt.mpr hi]
    obtain ⟨τ,path⟩ := path_complete t p 0 d (by omega) init (by simpa only [Nat.zero_add] using ok)
    exact ⟨τ,(rule τ).mpr ⟨σ,gu,path⟩⟩

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

def evenIndex {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
def oddIndex {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩
def halfIndex {k : ℕ} (i : Fin (2*k)) : Fin k := ⟨i.val/2,by omega⟩

theorem index_pair {k : ℕ} (i : Fin (2*k)) : i=evenIndex (halfIndex i) ∨ i=oddIndex (halfIndex i) := by
  by_cases p : i.val%2=0
  · left; apply Fin.ext; change i.val=2*(i.val/2); omega
  · right; apply Fin.ext; change i.val=2*(i.val/2)+1; omega

def vectorWord {d : ℕ} (v : Fin d → Bool) := (List.finRange d).map v
def vectors {h n d : ℕ} (v : VectorInstance h n d) (x : Fin h) : Rows :=
  (List.finRange n).map (fun a => vectorWord (v x a))

theorem vector_width {h n d : ℕ} (v : VectorInstance h n d) (x : Fin h) : ∀ row∈vectors v x, row.length=d := by
  rintro _ he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; simp [vectorWord]

def instanceTables {k n d : ℕ} (v : VectorInstance (2*k) n d) (i : Fin k) : PairTable d :=
  ⟨vectors v (evenIndex i),vectors v (oddIndex i),vector_width v (evenIndex i),vector_width v (oddIndex i)⟩

def matchingWord {k n d : ℕ} (v : VectorInstance (2*k) n d) : W :=
  repeatedTables (arenaRows (instanceTables v)) d

def combine {k n : ℕ} (a b : Fin k → Fin n) (i : Fin (2*k)) : Fin n :=
  if i.val%2=0 then a (halfIndex i) else b (halfIndex i)

@[simp] theorem combine_even {k n : ℕ} (a b : Fin k → Fin n) (i : Fin k) : combine a b (evenIndex i)=a i := by
  have h : halfIndex (evenIndex i)=i := by apply Fin.ext; change 2*i.val/2=i.val; omega
  have yes : (evenIndex i).val%2=0 := by change (2*i.val)%2=0; omega
  simp only [combine,if_pos yes,h]

@[simp] theorem combine_odd {k n : ℕ} (a b : Fin k → Fin n) (i : Fin k) : combine a b (oddIndex i)=b i := by
  have h : halfIndex (oddIndex i)=i := by apply Fin.ext; change (2*i.val+1)/2=i.val; omega
  have no : (oddIndex i).val%2≠0 := by change (2*i.val+1)%2≠0; omega
  simp [combine,h,no]

theorem coord {d : ℕ} (v : Fin d → Bool) (j : Fin d) : (vectorWord v)[j.val]?.getD false=v j := by
  simp [vectorWord,j.isLt]

theorem vector_choice {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    (∃ p : Selection (instanceTables v), ∀ j<d, HasZero (instanceTables v) p j) ↔ OrthogonalChoice v := by
  classical
  constructor
  · rintro ⟨p,zero⟩
    have left (i : Fin k) : ∃ j : Fin n, vectorWord (v (evenIndex i) j)=(p i).v := by
      have mem : (p i).v∈(instanceTables v i).left := by rw [(p i).lhs]; exact List.mem_append_right _ (.head _)
      obtain ⟨a,_,eq⟩ := List.mem_map.mp mem; exact ⟨a,eq⟩
    have right (i : Fin k) : ∃ j : Fin n, vectorWord (v (oddIndex i) j)=(p i).w := by
      have mem : (p i).w∈(instanceTables v i).right := by rw [(p i).rhs]; exact List.mem_append_right _ (.head _)
      obtain ⟨a,_,eq⟩ := List.mem_map.mp mem; exact ⟨a,eq⟩
    choose a ha using left
    choose b hb using right
    refine ⟨combine a b,?_⟩
    intro j
    obtain ⟨i,h⟩ := zero j j.isLt
    change (p i).v[j.val]?.getD false=false ∨ (p i).w[j.val]?.getD false=false at h
    rw [←ha i,←hb i,coord,coord] at h
    rcases h with hx|hy
    · exact ⟨evenIndex i,by simpa using hx⟩
    · exact ⟨oddIndex i,by simpa using hy⟩
  · rintro ⟨sel,zero⟩
    have pick (i : Fin k) : ∃ p : Pick (instanceTables v i),
        p.v=vectorWord (v (evenIndex i) (sel (evenIndex i))) ∧ p.w=vectorWord (v (oddIndex i) (sel (oddIndex i))) := by
      have mem (x : Fin (2*k)) : vectorWord (v x (sel x))∈vectors v x := List.mem_map.mpr ⟨sel x,by simp,rfl⟩
      obtain ⟨L,A,hl,_⟩ := List.eq_append_cons_of_mem (mem (evenIndex i))
      obtain ⟨R,B,hr,_⟩ := List.eq_append_cons_of_mem (mem (oddIndex i))
      exact ⟨⟨L,_,A,R,_,B,hl,hr⟩,rfl,rfl⟩
    choose p hv hw using pick
    refine ⟨p,?_⟩
    intro j hj
    let l : Fin d := ⟨j,hj⟩
    obtain ⟨r,hr⟩ := zero l
    let i := halfIndex r
    refine ⟨i,?_⟩
    change (p i).v[l.val]?.getD false=false ∨ (p i).w[l.val]?.getD false=false
    rw [hv i,hw i,coord,coord]
    rcases index_pair r with h|h
    · left; exact (congrArg (fun x => v x (sel x) l) h).symm.trans hr
    · right; exact (congrArg (fun x => v x (sel x) l) h).symm.trans hr

/-- The same fixed expression works for every set size and every positive
dimension. No injectivity hypothesis is needed for the language reduction. -/
theorem matching_iff {k n d : ℕ} (hk : 0<k) (hd : 0<d) (v : VectorInstance (2*k) n d) :
    Matches (expression k) (matchingWord v) ↔ OrthogonalChoice v :=
  (tables_match (instanceTables v) hk hd).trans (vector_choice v)

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal

theorem flat_constant {α β : Type} (ls : List α) (f : α → List β) (s : ℕ) (width : ∀ a∈ls, (f a).length=s) :
    (ls.flatMap f).length=ls.length*s := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.flatMap_cons,List.length_append,width a (.head _),ih (fun x hx => width x (.tail _ hx))]
    simp [Nat.succ_mul,Nat.add_comm]

theorem fields_length (vs : Rows) (d : ℕ) (width : ∀ v∈vs, v.length=d) :
    (Triangle.fieldsWord vs).length=vs.length*(d+1) := by
  apply flat_constant
  intro v hv; simp [Triangle.fieldWord,Triangle.bitWord,width v hv]

theorem instance_arena_length {k n d : ℕ} (v : VectorInstance (2*k) n d) (i : Fin k) :
    (instanceTables v i).word.length=2*n*(d+1)+4 := by
  let t := instanceTables v i
  have hl := fields_length t.left d t.leftWidth
  have hr := fields_length t.right d t.rightWidth
  have ln : t.left.length=n := by simp [t,instanceTables,vectors]
  have rn : t.right.length=n := by simp [t,instanceTables,vectors]
  change (arena t.left t.right).length=_
  simp only [arena,side,List.length_append,List.length_reverse,List.length_cons,List.length_nil,hl,hr,ln,rn]
  ring

theorem table_length {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    (arenaRows (instanceTables v)).flatten.length=k*(2*n*(d+1)+4) := by
  simpa only [arenaRows,tableRows,←List.flatMap_def,List.length_finRange] using
    flat_constant (List.finRange k) (fun i => (instanceTables v i).word) (2*n*(d+1)+4)
      (fun i _ => instance_arena_length v i)

theorem repeated_eq (rows : List W) (s : ℕ) :
    (List.replicate s rows).flatten.flatten= (List.replicate s rows.flatten).flatten := by
  induction s with
  | zero => rfl
  | succ s ih => simp [List.replicate_succ,ih]

theorem matching_length {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    (matchingWord v).length=(d+1)*(k*(2*n*(d+1)+4)) := by
  change (List.replicate (d+1) (arenaRows (instanceTables v))).flatten.flatten.length=_
  rw [repeated_eq]
  have size (s : ℕ) (xs : W) : (List.replicate s xs).flatten.length=s*xs.length := by
    induction s with
    | zero => simp
    | succ i ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  rw [size,table_length]

def rawBits {h n d : ℕ} (v : VectorInstance h n d) :=
  (List.finRange h).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange d).map (fun l => if v i j l then 1 else 0)

theorem raw_length {h n d : ℕ} (v : VectorInstance h n d) : (rawBits v).length=h*(n*d) := by
  change ((List.finRange h).flatMap _).length=_
  rw [flat_constant (s := n*d) (width := by
    intro i _
    rw [flat_constant (s := d) (width := by intro j _; simp),List.length_finRange]),List.length_finRange]

theorem code_length {h n d : ℕ} (v : VectorInstance h n d) : (vectorCode v).length=3+h*(n*d) := by
  simp only [vectorCode,List.length_append,List.length_cons,List.length_nil]
  exact congrArg (3+·) (raw_length v)

theorem raw_boolean {h n d : ℕ} (v : VectorInstance h n d) {b : ℕ} (hb : b∈rawBits v) : b≤1 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hb
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hj
  split <;> decide

theorem nearlinear_length {k n : ℕ} (v : VectorInstance (2*k) n (squareLogDimension n)) :
    (matchingWord v).length+2≤32*(k+1)*(n+2)*(logFactor n)^4 := by
  let l := logFactor n
  have hl : 1≤l := by simp [l,logFactor]
  have l2 : 1≤l^2 := Nat.one_le_pow _ _ hl
  have l4 : 1≤l^4 := Nat.one_le_pow _ _ hl
  have ds : l^2+1≤2*l^2 := by omega
  have ss := Nat.mul_le_mul ds ds
  have nn := Nat.mul_le_mul_left (2*k*n) ss
  have lin := Nat.mul_le_mul_left (4*k) ds
  have pow := Nat.pow_le_pow_right hl (by decide : 2≤4)
  rw [matching_length]
  change (l^2+1)*(k*(2*n*(l^2+1)+4))+2≤32*(k+1)*(n+2)*l^4
  nlinarith [Nat.mul_le_mul_left k pow,Nat.zero_le (k*n*l^4)]

end BackreferenceMatching.Orthogonal
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer var_read)

private def fillGuard : Cond := .lt (.var "ptr") (.var "rankCount")
private def fillBody : Com := seq [.read "a",.store "rank" (.var "ptr") (.var "a"),Triangle.Machine.inc "ptr"]

private def RankPrefix (B : ℕ) (pre : List ℕ) (s : Env) : Prop :=
  s.vars "ptr"=pre.length ∧ s.arrs "rank"=pre++List.replicate (B-pre.length) 0

private structure InputFrame (s t : Env) : Prop where
  vars : ∀ k, k≠"ptr" → k≠"a" → t.vars k=s.vars k
  arrays : ∀ k, k≠"rank" → t.arrs k=s.arrs k
  out : t.out=s.out

private theorem InputFrame.refl (s : Env) : InputFrame s s := ⟨fun _ _ _ => rfl,fun _ _ => rfl,rfl⟩
private theorem InputFrame.trans {s t u : Env} (f : InputFrame s t) (g : InputFrame t u) : InputFrame s u :=
  ⟨fun k a b => (g.vars k a b).trans (f.vars k a b),fun k a => (g.arrays k a).trans (f.arrays k a),g.out.trans f.out⟩

private theorem fill_run (B : ℕ) (tail pre : List ℕ) (s : Env) (buf : RankPrefix B pre s)
    (src : s.inp=tail) (stop : s.vars "rankCount"=pre.length+tail.length) (fit : pre.length+tail.length<B)
    (vals : ∀ x∈tail, x<B) :
    ∃ t, NativeRun B (.while fillGuard fillBody) s t (14*tail.length+4) ∧
      RankPrefix B (pre++tail) t ∧ InputFrame s t := by
  induction tail generalizing pre s with
  | nil =>
    have guard := evalB_condLt (var_read buf.1 (by omega : pre.length<B)) (var_read stop fit)
    exact ⟨s,Lax808846Proofs.Reasoning.Run.while_false (c := fillBody)
      (by simpa [fillGuard] using guard),by simpa using buf,InputFrame.refl _⟩
  | cons v tail ih =>
    simp only [List.length_cons] at stop fit
    let a := {s.setVar "a" v with inp := tail}
    let b := a.setArr "rank" pre.length v
    let z := b.setVar "ptr" (pre.length+1)
    have g := evalB_condLt (var_read buf.1 (by omega : pre.length<B)) (var_read stop fit)
    have yes : fillGuard.evalB B s=some true := by simpa [fillGuard] using g
    have rd := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "a") src
    have ap : a.vars "ptr"=pre.length := by simpa [a] using buf.1
    have put := Lax808846Proofs.Reasoning.Run.store (a := "rank") (var_read ap (by omega : pre.length<B))
      (var_read (show a.vars "a"=v by simp [a]) (vals v (.head _))) (by
        change pre.length<(s.arrs "rank").length; rw [buf.2,List.length_append,List.length_replicate]; omega)
    have step := inc_run (B := B) b "ptr" pre.length ap (by omega)
    have run : NativeRun B fillBody s z 10 := rd.seq (put.seq (step.seq Lax808846Proofs.Reasoning.Run.skip)) |>.mono (by decide)
    have zb : RankPrefix B (pre++[v]) z := by
      refine ⟨by simp [z],?_⟩
      change (s.arrs "rank").set pre.length v=_
      have rem : B-pre.length=(B-(pre.length+1))+1 := by omega
      rw [buf.2,List.set_append_right _ _ (le_refl _),Nat.sub_self,rem,List.replicate_succ,List.set_cons_zero]
      simp [List.append_assoc]
    have fz : InputFrame s z := by
      exact ⟨fun k hp ha => by simp [z,b,a,hp,ha],fun k hk => by simp [z,b,a,hk],rfl⟩
    obtain ⟨t,rest,rt,ft⟩ := ih (pre++[v]) z zb rfl
      (by rw [fz.vars _ (by decide) (by decide),stop]; simp; omega)
      (by simp only [List.length_append,List.length_singleton]; omega) (fun x hx => vals x (.tail _ hx))
    refine ⟨t,(OutputRAM.while_step yes run rest).mono ?_,by simpa [List.append_assoc] using rt,fz.trans ft⟩
    change 1+3+10+(14*tail.length+4)≤14*(tail.length+1)+4; omega

theorem ingest_input {h n d : ℕ} (v : VectorInstance h n d) (B : ℕ)
    (small : h<B ∧ n<B ∧ d<B ∧ n*d<B ∧ h*(n*d)<B ∧ 1<B) :
    let s := initEnv (fun _ => B) (vectorCode v)
    ∃ t, NativeRun B ingest s t (14*(rawBits v).length+16) ∧ RawAt (rawBits v) t ∧
      Buffer B [] t ∧ t.vars "row"=0 ∧ t.vars "arc"=n*d ∧ t.vars "edges"=n ∧ t.vars "u"=d ∧
      t.arrs "guest"=List.replicate B 0 ∧ t.out=[] := by
  intro s
  let xs := rawBits v
  let a := {s.setVar "vertices" h with inp := n::d::xs}
  let b := {a.setVar "edges" n with inp := d::xs}
  let c := {b.setVar "u" d with inp := xs}
  let e := c.setVar "arc" (n*d)
  let z := e.setVar "rankCount" (h*(n*d))
  obtain ⟨hf,nf,df,af,rf,one⟩ := small
  have r1 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "vertices") (show s.inp=h::n::d::xs from rfl)
  have r2 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "edges") (show a.inp=n::d::xs from rfl)
  have r3 := Lax808846Proofs.Reasoning.Run.read (B := B) (x := "u") (show b.inp=d::xs from rfl)
  have r4 := Lax808846Proofs.Reasoning.Run.assign (x := "arc") (evalB_bin (op := .mul)
    (var_read (show c.vars "edges"=n by simp [c,b]) nf) (var_read (show c.vars "u"=d by simp [c]) df) af)
  have r5 := Lax808846Proofs.Reasoning.Run.assign (x := "rankCount") (evalB_bin (op := .mul)
    (var_read (show e.vars "vertices"=h by simp [a,b,c,e]) hf) (var_read (show e.vars "arc"=n*d by simp [e]) af) rf)
  obtain ⟨t,loop,stored,frame⟩ := fill_run B xs [] z ⟨rfl,by simp [z,e,c,b,a,s,initEnv]⟩ rfl
    (by simp [z,xs,raw_length]) (by simpa [xs,raw_length] using rf)
    (fun x hx => (raw_boolean v hx).trans_lt one)
  refine ⟨t,(r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (loop.seq Lax808846Proofs.Reasoning.Run.skip)))))).mono ?_,?_,
    ⟨frame.vars _ (by decide) (by decide),by simp,by rw [frame.arrays "buffer" (by decide)]; rfl⟩,
    frame.vars _ (by decide) (by decide),frame.vars _ (by decide) (by decide),frame.vars _ (by decide) (by decide),
    frame.vars _ (by decide) (by decide),frame.arrays _ (by decide),frame.out⟩
  · change 1+(1+(1+(4+(4+(14*xs.length+4+1)))))≤14*xs.length+16; omega
  · intro i hi
    rw [stored.2,List.nil_append,List.getElem?_append_left hi]

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer Preserved appendCell var_read emit_run)

def BitKeys : List String := ["ptr","nodes","len"]
def SideKeys := "b"::BitKeys
def PairKeys := "row"::"bits"::SideKeys

theorem emit_keep {ks : List String} (s : Env) (v : ℕ) (l : "len"∈ks) : Preserved ks s (appendCell s v) := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro k hk
    have ne : k≠"len" := fun eq => hk (eq ▸ l)
    simp [Triangle.Machine.appendCell,ne]
  · intro k hk; simp [Triangle.Machine.appendCell,hk]

theorem Scan.next {raw : List ℕ} {rev : Bool} {p v q : ℕ} {tail : List ℕ} (h : Scan raw rev p (v::tail) q) :
    ∃ i, p=(if rev then i+1 else i) ∧ raw[i]?=some v ∧ Scan raw rev (if rev then i else i+1) tail q := by
  cases h with
  | forward hit rest => exact ⟨_,rfl,hit,rest⟩
  | backward hit rest => exact ⟨_,rfl,hit,rest⟩

private theorem send_raw {B i v : ℕ} {raw xs : List ℕ} (s : Env) (h : RawAt raw s) (hit : raw[i]?=some v)
    (cap : raw.length<B) (val : v<B) (buf : Buffer B xs s) (space : xs.length+1<B) (pos : s.vars "ptr"=i) :
    NativeRun B (Triangle.Machine.emit (.get "rank" (.var "ptr"))) s (appendCell s v) 9 := by
  have ix := (List.getElem?_eq_some_iff.mp hit).choose
  exact emit_run B B s xs _ v buf (by omega) space
    (evalB_get (var_read pos (ix.trans cap)) ((h i ix).trans hit) val)

theorem send_bit {B i v count : ℕ} {raw xs : List ℕ} (rev : Bool) (s : Env) (tab : RawAt raw s)
    (hit : raw[i]?=some v) (cap : raw.length<B) (val : v<B) (buf : Buffer B xs s) (space : xs.length+1<B)
    (cnt : s.vars "nodes"=count+1) (cf : count+1<B) (pos : s.vars "ptr"=if rev then i+1 else i) :
    ∃ t, NativeRun B (sendBit rev) s t 18 ∧ Buffer B (xs++[v]) t ∧ Preserved BitKeys s t ∧
      t.vars "nodes"=count ∧ t.vars "ptr"=(if rev then i else i+1) := by
  have ix := (List.getElem?_eq_some_iff.mp hit).choose
  cases rev with
  | false =>
    let a := appendCell s v
    let b := a.setVar "ptr" (i+1)
    let t := b.setVar "nodes" count
    have f1 : Preserved BitKeys s a := emit_keep s v (by decide)
    have f2 : Preserved BitKeys a b := Preserved.assign a "ptr" (i+1) (by decide)
    have f3 : Preserved BitKeys b t := Preserved.assign b "nodes" count (by decide)
    have r := send_raw s tab hit cap val buf space pos
    have pa : a.vars "ptr"=i := by simpa [a,Triangle.Machine.appendCell] using pos
    have tick := inc_run (B := B) a "ptr" i pa (by omega)
    have nb : b.vars "nodes"=count+1 := by simpa [b,a,Triangle.Machine.appendCell] using cnt
    have decr := dec_run b "nodes" count nb cf
    exact ⟨t,r.seq (tick.seq (decr.seq Lax808846Proofs.Reasoning.Run.skip)),
      ((buf.push v (by omega)).setVar _ _ (by decide : "ptr"≠"len")).setVar _ _ (by decide : "nodes"≠"len"),
      (f1.trans f2).trans f3,by simp [t],by simp [t,b]⟩
  | true =>
    let a := s.setVar "ptr" i
    let b := appendCell a v
    let t := b.setVar "nodes" count
    have f1 : Preserved BitKeys s a := Preserved.assign s "ptr" i (by decide)
    have f2 : Preserved BitKeys a b := emit_keep a v (by decide)
    have f3 : Preserved BitKeys b t := Preserved.assign b "nodes" count (by decide)
    have move := dec_run (B := B) s "ptr" i pos (by omega)
    have before : Buffer B xs a := buf.setVar _ _ (by decide : "ptr"≠"len")
    have r := send_raw a (tab.keep f1) hit cap val before space (by simp [a])
    have nb : b.vars "nodes"=count+1 := by simpa [b,a,Triangle.Machine.appendCell] using cnt
    have decr := dec_run b "nodes" count nb cf
    exact ⟨t,move.seq (r.seq (decr.seq Lax808846Proofs.Reasoning.Run.skip)),
      ((before.push v (by omega)).setVar _ _ (by decide : "nodes"≠"len")),(f1.trans f2).trans f3,
      by simp [t],by simp [t,b,a,Triangle.Machine.appendCell]⟩

theorem send_bits (B : ℕ) (raw : List ℕ) (rev : Bool) (bits : List ℕ) (p q : ℕ) (path : Scan raw rev p bits q)
    (s : Env) (xs : List ℕ) (tab : RawAt raw s) (rawFit : raw.length<B) (vals : ∀ v∈bits, v<B)
    (buf : Buffer B xs s) (space : xs.length+bits.length<B) (cnt : s.vars "nodes"=bits.length) (pos : s.vars "ptr"=p) :
    ∃ t, NativeRun B (.while (positive "nodes") (sendBit rev)) s t (22*bits.length+4) ∧
      Buffer B (xs++bits) t ∧ Preserved BitKeys s t ∧ t.vars "ptr"=q := by
  induction bits generalizing p s xs with
  | nil =>
    cases path
    have cond := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read cnt (by simp; omega))
    have stop := Lax808846Proofs.Reasoning.Run.while_false (c := sendBit rev)
      (show (positive "nodes").evalB B s=some false by simpa [positive] using cond)
    exact ⟨s,stop,by simpa using buf,Preserved.refl ..,pos⟩
  | cons v vs ih =>
    obtain ⟨i,ip,hit,tail⟩ := path.next
    simp only [List.length_cons] at space cnt
    have cond := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read cnt (by omega))
    have yes : (positive "nodes").evalB B s=some true := by simpa [positive] using cond
    obtain ⟨a,r,ba,fa,na,pa⟩ := send_bit rev s tab hit rawFit (vals v (.head _)) buf (by omega) cnt (by omega) (pos.trans ip)
    obtain ⟨t,rest,bt,ft,pt⟩ := ih _ tail a (xs++[v]) (tab.keep fa) (fun z hz => vals z (.tail _ hz)) ba
      (by simp only [List.length_append,List.length_singleton]; omega) na pa
    refine ⟨t,(OutputRAM.while_step yes r rest).mono ?_,by simpa [List.append_assoc] using bt,fa.trans ft,pt⟩
    change 1+3+18+(22*vs.length+4)≤22*(vs.length+1)+4; omega

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer Preserved appendCell var_read)

def rowBytes (rows : List (List ℕ)) := rows.flatMap (·++[2])

theorem send_vector (B : ℕ) (raw : List ℕ) (rev : Bool) (bits : List ℕ) (p q count : ℕ)
    (path : Scan raw rev p bits q) (s : Env) (xs : List ℕ) (tab : RawAt raw s) (rawFit : raw.length<B)
    (vals : ∀ v∈bits, v<B) (buf : Buffer B xs s) (space : xs.length+bits.length+1<B)
    (dim : s.vars "u"=bits.length) (cnt : s.vars "b"=count+1) (cf : count+1<B) (pos : s.vars "ptr"=p) (hB : 2<B) :
    ∃ t, NativeRun B (sendVector rev) s t (22*bits.length+19) ∧ Buffer B (xs++(bits++[2])) t ∧
      Preserved SideKeys s t ∧ t.vars "ptr"=q ∧ t.vars "b"=count := by
  let a := s.setVar "nodes" bits.length
  have fst := Lax808846Proofs.Reasoning.Run.assign (x := "nodes") (var_read dim (by omega : bits.length<B))
  have f1 : Preserved BitKeys s a := Preserved.assign s _ _ (by decide)
  obtain ⟨z,run,bz,fz,pz⟩ := send_bits B raw rev bits p q path a xs (tab.keep f1) rawFit vals
    (buf.setVar _ _ (by decide)) (by omega) (by simp [a]) (by simpa [a] using pos)
  have zz := f1.trans fz
  have rem : (xs++bits).length+1<B := by simpa using space
  obtain ⟨mark,bout,_⟩ := emit_marker B z 2 _ bz hB rem
  let c := appendCell z 2
  have fm : Preserved BitKeys z c := emit_keep z 2 (by decide)
  have fc := zz.trans fm
  have cc : c.vars "b"=count+1 := (fc.vars _ (by decide)).trans cnt
  let t := c.setVar "b" count
  have fin := dec_run c "b" count cc cf
  have ft : Preserved SideKeys c t := Preserved.assign c _ _ (.head _)
  refine ⟨t,(fst.seq (run.seq (mark.seq (fin.seq Lax808846Proofs.Reasoning.Run.skip)))).mono ?_,?_,
    (fc.more "b").trans ft,?_,by simp [t]⟩
  · change 2+(22*bits.length+4+(8+(4+1)))≤22*bits.length+19; omega
  · simpa only [List.append_assoc] using bout.setVar "b" count (by decide : "b"≠"len")
  · simpa [t,c,Triangle.Machine.appendCell] using pz

theorem send_vectors (B d : ℕ) (raw : List ℕ) (rev : Bool) (rows : List (List ℕ)) (p q : ℕ)
    (path : Scan raw rev p rows.flatten q) (width : ∀ row∈rows, row.length=d) (s : Env) (xs : List ℕ)
    (tab : RawAt raw s) (rawFit : raw.length<B) (vals : ∀ row∈rows, ∀ v∈row, v<B)
    (buf : Buffer B xs s) (space : xs.length+(rowBytes rows).length<B)
    (dim : s.vars "u"=d) (count : s.vars "b"=rows.length) (cntFit : rows.length<B) (pos : s.vars "ptr"=p) (hB : 2<B) :
    ∃ t, NativeRun B (.while (positive "b") (sendVector rev)) s t ((22*d+23)*rows.length+4) ∧
      Buffer B (xs++rowBytes rows) t ∧ Preserved SideKeys s t ∧ t.vars "ptr"=q := by
  induction rows generalizing p s xs with
  | nil =>
    cases path
    have cond := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read count cntFit)
    have stop := Lax808846Proofs.Reasoning.Run.while_false (c := sendVector rev)
      (show (positive "b").evalB B s=some false by simpa [positive] using cond)
    exact ⟨s,stop,by simpa [rowBytes] using buf,Preserved.refl ..,pos⟩
  | cons row rows ih =>
    obtain ⟨a,first,rest⟩ := path.split
    have cond := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read count cntFit)
    have yes : (positive "b").evalB B s=some true := by simpa [positive] using cond
    have len := width row (.head _)
    have bytes : rowBytes (row::rows)=(row++[2])++rowBytes rows := rfl
    rw [bytes,List.length_append,List.length_append,List.length_singleton] at space
    obtain ⟨z,step,bz,fz,pz,cz⟩ := send_vector B raw rev row p a rows.length first s xs tab rawFit
      (vals row (.head _)) buf (by omega) (dim.trans len.symm) count cntFit pos hB
    obtain ⟨t,run,bt,ft,pt⟩ := ih a rest (fun r hr => width r (.tail _ hr)) z (xs++(row++[2])) (tab.keep fz)
      (fun r hr => vals r (.tail _ hr)) bz (by simp only [List.length_append,List.length_singleton]; omega)
      ((fz.vars _ (by decide)).trans dim) cz (by simpa using Nat.lt_trans (Nat.lt_succ_self _) cntFit) pz
    refine ⟨t,(OutputRAM.while_step yes step run).mono ?_,by simpa only [bytes,List.append_assoc] using bt,fz.trans ft,pt⟩
    change 1+3+(22*row.length+19)+((22*d+23)*rows.length+4)≤(22*d+23)*(rows.length+1)+4
    rw [len,Nat.mul_add]; omega

theorem send_side (B d : ℕ) (raw : List ℕ) (rev : Bool) (rows : List (List ℕ)) (p q : ℕ)
    (path : Scan raw rev p rows.flatten q) (width : ∀ row∈rows, row.length=d) (s : Env) (xs : List ℕ)
    (tab : RawAt raw s) (rawFit : raw.length<B) (vals : ∀ row∈rows, ∀ v∈row, v<B)
    (buf : Buffer B xs s) (space : xs.length+1+(rowBytes rows).length<B)
    (dim : s.vars "u"=d) (count : s.vars "edges"=rows.length) (cntFit : rows.length<B) (pos : s.vars "ptr"=p) (hB : 2<B) :
    ∃ t, NativeRun B (sendSide rev) s t ((22*d+23)*rows.length+15) ∧
      Buffer B (xs++2::rowBytes rows) t ∧ Preserved SideKeys s t ∧ t.vars "ptr"=q := by
  obtain ⟨mark,ba,_⟩ := emit_marker B s 2 xs buf hB (by omega)
  let a := appendCell s 2
  let b := a.setVar "b" rows.length
  have f1 : Preserved SideKeys s a := emit_keep s 2 (by decide)
  have f2 : Preserved SideKeys a b := Preserved.assign a _ _ (.head _)
  have ab := f1.trans f2
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "b") (var_read ((f1.vars _ (by decide)).trans count) cntFit)
  have bp : b.vars "ptr"=p := by simpa [b,a,Triangle.Machine.appendCell] using pos
  obtain ⟨z,loop,bz,fz,pz⟩ := send_vectors B d raw rev rows p q path width b (xs++[2]) (tab.keep ab) rawFit vals
    (ba.setVar _ _ (by decide)) (by simp only [List.length_append,List.length_singleton]; exact space)
    ((ab.vars _ (by decide)).trans dim) (by simp [b]) cntFit bp hB
  refine ⟨z,(mark.seq (init.seq (loop.seq Lax808846Proofs.Reasoning.Run.skip))).mono ?_,
    by simpa [List.append_assoc] using bz,ab.trans fz,pz⟩
  change 8+(2+((22*d+23)*rows.length+4+1))≤(22*d+23)*rows.length+15; omega

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

def byte (b : Bool) : ℕ := if b then 1 else 0
def toBytes (vs : Rows) := vs.map (List.map byte)
def revRows (rows : List (List ℕ)) := (rows.map List.reverse).reverse
abbrev Material := List (List ℕ) × List (List ℕ)
def materials {k n d : ℕ} (v : VectorInstance (2*k) n d) : List Material :=
  (List.finRange k).map fun i => (toBytes (vectors v (evenIndex i)),toBytes (vectors v (oddIndex i)))
def inputBlock (t : Material) := t.1.flatten++t.2.flatten
def arenaBytes (t : Material) := (2::rowBytes (revRows t.1))++3::((2::rowBytes t.2)++[4])

theorem rowBytes_append (xs ys : List (List ℕ)) : rowBytes (xs++ys)=rowBytes xs++rowBytes ys := by simp [rowBytes]

theorem reverse_rows_flat (xs : List (List ℕ)) : (revRows xs).flatten=xs.flatten.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [revRows,List.map_cons,List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.reverse_append] at ih ⊢
    rw [ih]

theorem reverse_side_bytes (xs : List (List ℕ)) : (2::rowBytes xs).reverse=2::rowBytes (revRows xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have left : 2::rowBytes (a::xs)=(2::a)++(2::rowBytes xs) := by simp [rowBytes,List.append_assoc]
    rw [left,List.reverse_append,ih]
    simp [revRows,rowBytes,List.append_assoc]

theorem bit_as_byte (b : Bool) : (Triangle.bitLetter b).val=byte b := by cases b <;> rfl

theorem side_bytes (vs : Rows) : wordCode (side vs)=2::rowBytes (toBytes vs) := by
  simp [side,wordCode,Triangle.fieldsWord,Triangle.fieldWord,Triangle.bitWord,rowBytes,toBytes,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,bit_as_byte]

theorem arena_bytes (u v : Rows) : wordCode (arena u v)=arenaBytes (toBytes u,toBytes v) := by
  change ((side u).reverse++3::(side v++[4])).map Fin.val=_
  simp only [List.map_append,List.map_reverse,List.map_cons,List.map_nil]
  change (wordCode (side u)).reverse++3::(wordCode (side v)++[4])=_
  rw [side_bytes,side_bytes,reverse_side_bytes]; rfl

theorem table_bytes {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    wordCode (arenaRows (instanceTables v)).flatten=(materials v).flatMap arenaBytes := by
  simp only [wordCode,arenaRows,tableRows,←List.flatMap_def,List.map_flatMap,materials,List.flatMap_map,Function.comp_def]
  apply congrArg (fun f : Fin k → List ℕ => (List.finRange k).flatMap f)
  funext i
  exact arena_bytes _ _

theorem parity_range (k : ℕ) : (List.range k).flatMap (fun i=>[2*i,2*i+1])=List.range (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,ih,show 2*(k+1)=2*k+1+1 by omega,List.range_succ (n := 2*k+1),List.range_succ (n := 2*k)]
    simp [List.append_assoc]

theorem values_range (k : ℕ) : (List.finRange k).map Fin.val=List.range k := by
  apply List.ext_getElem <;> simp

theorem grouped_indices (k : ℕ) :
    (List.finRange k).flatMap (fun i=>[evenIndex i,oddIndex i])=List.finRange (2*k) := by
  have inj {a b : List (Fin (2*k))} (h : a.map Fin.val=b.map Fin.val) : a=b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons a xs ih =>
      cases b with
      | nil => simp at h
      | cons b ys =>
        obtain ⟨e,es⟩ := List.cons.inj h
        rw [Fin.ext e,ih es]
  apply inj
  rw [values_range]
  have p := parity_range k
  rw [←values_range k,List.flatMap_map] at p
  simpa [List.map_flatMap,Function.comp_def,evenIndex,oddIndex] using p

theorem raw_bytes {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    rawBits v=(materials v).flatMap inputBlock := by
  unfold rawBits
  rw [←grouped_indices k,List.flatMap_assoc]
  simp [materials,inputBlock,toBytes,vectors,vectorWord,List.flatMap_map,←List.flatMap_def,List.map_map,
    Function.comp_def,byte]

def Uniform (n d : ℕ) (xs : List (List ℕ)) : Prop :=
  xs.length=n ∧ ∀ row∈xs, row.length=d ∧ ∀ a∈row, a≤1

theorem uniform_vectors {h n d : ℕ} (v : VectorInstance h n d) (i : Fin h) :
    Uniform n d (toBytes (vectors v i)) := by
  refine ⟨by simp [toBytes,vectors],?_⟩
  intro row mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  refine ⟨by simpa using vector_width v i r hr,?_⟩
  intro a ha
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  cases u <;> decide

theorem materials_uniform {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    ∀ t∈materials v, Uniform n d t.1 ∧ Uniform n d t.2 := by
  rintro _ mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨uniform_vectors ..,uniform_vectors ..⟩

theorem Uniform.rev {n d : ℕ} {xs : List (List ℕ)} (h : Uniform n d xs) : Uniform n d (revRows xs) := by
  refine ⟨by simpa [revRows] using h.1,?_⟩
  intro row mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  obtain ⟨w,b⟩ := h.2 r hr
  exact ⟨by simpa using w,fun x hx => b x (List.mem_reverse.mp hx)⟩

theorem Uniform.flat_length {n d : ℕ} {xs : List (List ℕ)} (h : Uniform n d xs) : xs.flatten.length=n*d := by
  have f := flat_constant xs id d (fun r hr => (h.2 r hr).1)
  simpa [h.1] using f

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer Preserved appendCell var_read)

def pairTime (n d : ℕ) := 2*((22*d+23)*n)+60

theorem send_pair (B n d : ℕ) (t : Material) (raw pre post xs : List ℕ) (s : Env)
    (split : raw=pre++inputBlock t++post) (lu : Uniform n d t.1) (ru : Uniform n d t.2)
    (tab : RawAt raw s) (buf : Buffer B xs s) (cap : raw.length<B) (space : xs.length+(arenaBytes t).length<B)
    (row : s.vars "row"=pre.length) (arc : s.vars "arc"=n*d) (dim : s.vars "u"=d)
    (cnt : s.vars "edges"=n) (nf : n<B) (hB : 4<B) :
    ∃ u, NativeRun B sendPair s u (pairTime n d) ∧ Buffer B (xs++arenaBytes t) u ∧
      Preserved PairKeys s u ∧ u.vars "row"=(pre++inputBlock t).length := by
  let m := pre.length+n*d
  let e := (pre++inputBlock t).length
  let ls := revRows t.1
  let rs := t.2
  let lbuf := 2::rowBytes ls
  let rbuf := 2::rowBytes rs
  have lu' : Uniform n d ls := lu.rev
  have ln := lu.flat_length
  have rn := ru.flat_length
  have endEq : e=m+n*d := by simp [e,m,inputBlock,ln,rn,Nat.add_assoc]
  have rf := cap
  rw [split] at rf
  change (pre++inputBlock t++post).length<B at rf
  simp only [List.length_append,inputBlock,ln,rn] at rf
  have mf : m<B := by dsimp [m]; omega
  have ef : e<B := by rw [endEq]; dsimp [m]; omega
  have ll : Scan raw true m ls.flatten pre.length := by
    have p := (scan_slice pre t.1.flatten (t.2.flatten++post)).reverse
    simpa only [m,ls,reverse_rows_flat,split,inputBlock,List.append_assoc,ln] using p
  have rr : Scan raw false m rs.flatten e := by
    have p := scan_slice (pre++t.1.flatten) t.2.flatten post
    simpa only [m,rs,e,split,inputBlock,List.append_assoc,List.length_append,ln,rn,Nat.add_assoc] using p
  have total : arenaBytes t=lbuf++[3]++rbuf++[4] := by simp [arenaBytes,lbuf,rbuf,ls,rs,List.append_assoc]
  rw [total] at space
  simp only [List.length_append,List.length_singleton] at space
  have wl : lbuf.length=(rowBytes ls).length+1 := rfl
  have wr : rbuf.length=(rowBytes rs).length+1 := rfl
  let a := s.setVar "bits" m
  let b := a.setVar "ptr" m
  have fa : Preserved PairKeys s a := Preserved.assign s _ _ (by decide)
  have fb : Preserved PairKeys a b := Preserved.assign a _ _ (by decide)
  have ab := fa.trans fb
  have midpoint := Lax808846Proofs.Reasoning.Run.assign (x := "bits") (evalB_bin (op := .add)
    (var_read row (by omega : pre.length<B)) (var_read arc (by omega : n*d<B)) mf)
  have start := Lax808846Proofs.Reasoning.Run.assign (x := "ptr") (var_read (show a.vars "bits"=m by simp [a]) mf)
  obtain ⟨c,left,bc,fc,_⟩ := send_side B d raw true ls m pre.length ll (fun v hv => (lu'.2 v hv).1)
    b xs (tab.keep ab) cap (fun v hv x hx => ((lu'.2 v hv).2 x hx).trans_lt (by omega))
    ((buf.setVar "bits" _ (by decide)).setVar "ptr" _ (by decide))
    (by omega)
    ((ab.vars _ (by decide)).trans dim) (((ab.vars _ (by decide)).trans cnt).trans lu'.1.symm)
    (lu'.1 ▸ nf) (by simp [b]) (by omega)
  let u := appendCell c 3
  have lenL : (xs++lbuf).length+1<B := by simp; omega
  obtain ⟨sep,bu,_⟩ := emit_marker B c 3 (xs++lbuf) bc (by omega) lenL
  have fu : Preserved SideKeys c u := emit_keep c 3 (by decide)
  have buFrame := fc.trans fu
  have cu : u.vars "bits"=m := (buFrame.vars _ (by decide)).trans (by simp [b,a])
  let z := u.setVar "ptr" m
  have fz : Preserved SideKeys u z := Preserved.assign u _ _ (by decide)
  have bz := buFrame.trans fz
  have sz := Lax808846Proofs.Reasoning.Run.assign (x := "ptr") (var_read cu mf)
  have az := ab.trans ((bz.more "bits").more "row")
  obtain ⟨g,right,bg,fg,pg⟩ := send_side B d raw false rs m e rr (fun v hv => (ru.2 v hv).1)
    z ((xs++lbuf)++[3]) (tab.keep az) cap (fun v hv x hx => ((ru.2 v hv).2 x hx).trans_lt (by omega))
    (bu.setVar "ptr" _ (by decide))
    (by simp only [List.length_append,List.length_singleton]; omega)
    ((az.vars _ (by decide)).trans dim) (((az.vars _ (by decide)).trans cnt).trans ru.1.symm)
    (ru.1 ▸ nf) (by simp [z]) (by omega)
  let h := appendCell g 4
  have lenR : (((xs++lbuf)++[3])++rbuf).length+1<B := by simp only [List.length_append,List.length_singleton]; omega
  obtain ⟨finish,bh,_⟩ := emit_marker B g 4 _ bg (by omega) lenR
  have fh : Preserved SideKeys g h := emit_keep g 4 (by decide)
  have ph : h.vars "ptr"=e := by simpa [h,Triangle.Machine.appendCell] using pg
  let out := h.setVar "row" e
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "row") (var_read ph ef)
  have last : Preserved PairKeys h out := Preserved.assign h _ _ (.head _)
  have run := midpoint.seq (start.seq (left.seq (sep.seq (sz.seq (right.seq (finish.seq (save.seq Lax808846Proofs.Reasoning.Run.skip)))))))
  refine ⟨out,run.mono ?_,?_,(az.trans (((fg.trans fh).more "bits").more "row")).trans last,by simp [out,e]⟩
  · change 4+(2+((22*d+23)*ls.length+15+(8+(2+((22*d+23)*rs.length+15+(8+(2+1)))))))≤_
    rw [lu'.1,ru.1]; unfold pairTime; omega
  · simpa only [total,List.append_assoc] using bh.setVar "row" e (by decide)

theorem send_pairs (B n d : ℕ) (ts : List Material) (raw pre post xs : List ℕ) (s : Env)
    (split : raw=pre++ts.flatMap inputBlock++post)
    (uniform : ∀ t∈ts, Uniform n d t.1 ∧ Uniform n d t.2) (tab : RawAt raw s) (buf : Buffer B xs s)
    (cap : raw.length<B) (space : xs.length+(ts.flatMap arenaBytes).length<B)
    (row : s.vars "row"=pre.length) (arc : s.vars "arc"=n*d) (dim : s.vars "u"=d) (cnt : s.vars "edges"=n)
    (nf : n<B) (hB : 4<B) :
    ∃ u, NativeRun B (seq (List.replicate ts.length sendPair)) s u (pairTime n d*ts.length+1) ∧
      Buffer B (xs++ts.flatMap arenaBytes) u ∧ Preserved PairKeys s u := by
  induction ts generalizing s xs pre with
  | nil => exact ⟨s,Lax808846Proofs.Reasoning.Run.skip,by simpa using buf,Preserved.refl ..⟩
  | cons t ts ih =>
    obtain ⟨lu,ru⟩ := uniform t (.head _)
    simp only [List.flatMap_cons,List.length_append] at space
    obtain ⟨a,step,ba,fa,pa⟩ := send_pair B n d t raw pre (ts.flatMap inputBlock++post) xs s
      (by simpa [List.append_assoc] using split) lu ru tab buf cap (by omega) row arc dim cnt nf hB
    obtain ⟨u,run,bu,fu⟩ := ih (pre++inputBlock t) (xs++arenaBytes t) a
      (by simpa [List.append_assoc] using split) (fun v hv => uniform v (.tail _ hv))
      (tab.keep fa) ba (by simp only [List.length_append]; omega) pa
      ((fa.vars _ (by decide)).trans arc) ((fa.vars _ (by decide)).trans dim) ((fa.vars _ (by decide)).trans cnt)
    refine ⟨u,(step.seq run).mono ?_,by simpa [List.append_assoc] using bu,fa.trans fu⟩
    change pairTime n d+(pairTime n d*ts.length+1)≤pairTime n d*(ts.length+1)+1
    rw [Nat.mul_add]; omega

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer Preserved appendCell var_read emit_run)

private def guard : Cond := .lt (.var "ptr") (.var "rankCount")
private def copyBody := seq [Triangle.Machine.emit (.get "buffer" (.var "ptr")),Triangle.Machine.inc "ptr"]
private def copyKeys := ["ptr","len"]
private def repeatKeys := "v"::copyKeys

private theorem copy_tail (B : ℕ) (tail pre base xs : List ℕ) (s : Env)
    (whole : base=pre++tail) (first : ∀ i, i<base.length → xs[i]?=base[i]?)
    (buf : Buffer B xs s) (room : xs.length+tail.length<B) (bf : base.length<B)
    (pos : s.vars "ptr"=pre.length) (count : s.vars "rankCount"=base.length) (vals : ∀ v∈base, v<B) :
    ∃ t, NativeRun B (.while guard copyBody) s t (18*tail.length+4) ∧ Buffer B (xs++tail) t ∧ Preserved copyKeys s t := by
  induction tail generalizing s pre xs with
  | nil =>
    have same : base=pre := by simpa using whole
    rw [same] at bf count
    have cond := evalB_condLt (var_read pos bf) (var_read count bf)
    exact ⟨s,Lax808846Proofs.Reasoning.Run.while_false (c := copyBody) (by simpa [guard] using cond),
      by simpa using buf,Preserved.refl ..⟩
  | cons v tail ih =>
    have inBase : pre.length<base.length := by rw [whole,List.length_append,List.length_cons]; omega
    have firstCell : base[pre.length]?=some v := by simp [whole]
    have member := List.mem_of_getElem? firstCell
    have cur : xs[pre.length]?=some v := (first _ inBase).trans firstCell
    have ix := (List.getElem?_eq_some_iff.mp cur).choose
    have read : (s.arrs "buffer")[pre.length]?=some v := by rw [buf.2.2,List.getElem?_append_left ix,cur]
    have cond := evalB_condLt (var_read pos (inBase.trans bf)) (var_read count bf)
    have yes : guard.evalB B s=some true := by simpa [guard,inBase] using cond
    simp only [List.length_cons] at room
    let a := appendCell s v
    let z := a.setVar "ptr" (pre.length+1)
    have emitted := emit_run B B s xs (.get "buffer" (.var "ptr")) v buf (by omega) (by omega)
      (evalB_get (var_read pos (inBase.trans bf)) read (vals v member))
    have f1 : Preserved copyKeys s a := emit_keep s v (by decide)
    have f2 : Preserved copyKeys a z := Preserved.assign a _ _ (by decide)
    have step := inc_run (B := B) a "ptr" pre.length (by simpa [a,Triangle.Machine.appendCell] using pos) (by omega)
    have fr := f1.trans f2
    have ext (i : ℕ) (hi : i<base.length) : (xs++[v])[i]?=base[i]? := by
      have good : i<xs.length := by
        by_contra! bad
        have gone := List.getElem?_eq_none bad
        have haveOne := (first i hi).symm.trans gone
        simp [List.getElem?_eq_getElem hi] at haveOne
      rw [List.getElem?_append_left good,first i hi]
    obtain ⟨t,rest,bt,ft⟩ := ih (pre++[v]) (xs++[v]) z (by simpa [List.append_assoc] using whole) ext
      ((buf.push v (by omega)).setVar _ _ (by decide : "ptr"≠"len")) (by simp only [List.length_append,List.length_singleton]; omega)
      (by simp [z]) ((fr.vars _ (by decide)).trans count)
    have body : NativeRun B copyBody s z 14 := emitted.seq (step.seq Lax808846Proofs.Reasoning.Run.skip)
    refine ⟨t,(OutputRAM.while_step yes body rest).mono ?_,by simpa [List.append_assoc] using bt,fr.trans ft⟩
    change 1+3+14+(18*tail.length+4)≤18*(tail.length+1)+4; omega

private theorem copy_base (B : ℕ) (base extra : List ℕ) (s : Env) (v : ℕ)
    (buf : Buffer B (base++extra) s) (room : (base++extra).length+base.length<B)
    (counter : s.vars "v"=v+1) (cf : v+1<B) (count : s.vars "rankCount"=base.length) (vals : ∀ a∈base, a<B) :
    ∃ t, NativeRun B copyOnce s t (18*base.length+11) ∧ Buffer B ((base++extra)++base) t ∧
      Preserved repeatKeys s t ∧ t.vars "v"=v := by
  let a := s.setVar "ptr" 0
  have fa : Preserved copyKeys s a := Preserved.assign s _ _ (by decide)
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "ptr") (evalB_lit (σ := s) (by omega : 0<B))
  obtain ⟨z,run,bz,fz⟩ := copy_tail B base [] base (base++extra) a rfl (fun _ h => List.getElem?_append_left h)
    (buf.setVar _ _ (by decide)) room (by omega) (by simp [a]) ((fa.vars _ (by decide)).trans count) vals
  have fr := fa.trans fz
  let t := z.setVar "v" v
  have fin := dec_run z "v" v ((fr.vars _ (by decide)).trans counter) cf
  exact ⟨t,(init.seq (run.seq (fin.seq Lax808846Proofs.Reasoning.Run.skip))).mono
    (by change 2+(18*base.length+4+(4+1))≤18*base.length+11; omega),
    bz.setVar _ _ (by decide),(fr.more "v").trans (Preserved.assign _ _ _ (.head _)),by simp [t]⟩

theorem copies_length (base : List ℕ) (d : ℕ) : (List.replicate d base).flatten.length=d*base.length := by
  induction d with
  | zero => simp
  | succ i ih => simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul]; omega

private theorem copies_run (B d : ℕ) (base extra : List ℕ) (s : Env) (buf : Buffer B (base++extra) s)
    (room : (base++extra).length+d*base.length<B) (count : s.vars "rankCount"=base.length)
    (ctr : s.vars "v"=d) (cf : d<B) (vals : ∀ v∈base, v<B) :
    ∃ t, NativeRun B (.while (positive "v") copyOnce) s t ((18*base.length+15)*d+4) ∧
      Buffer B ((base++extra)++(List.replicate d base).flatten) t ∧ Preserved repeatKeys s t := by
  induction d generalizing extra s with
  | zero =>
    have cond := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read ctr cf)
    exact ⟨s,Lax808846Proofs.Reasoning.Run.while_false (c := copyOnce) (by simpa [positive] using cond),
      by simpa using buf,Preserved.refl ..⟩
  | succ d ih =>
    have cond := evalB_condLt (evalB_lit (σ := s) (by omega : 0<B)) (var_read ctr cf)
    have yes : (positive "v").evalB B s=some true := by simpa [positive] using cond
    rw [Nat.succ_mul] at room
    obtain ⟨z,step,bz,fz,cz⟩ := copy_base B base extra s d buf (by omega) ctr cf count vals
    obtain ⟨t,run,bt,ft⟩ := ih (extra++base) z (by simpa [List.append_assoc] using bz)
      (by simp only [List.length_append] at room ⊢; omega) ((fz.vars _ (by decide)).trans count) cz (by omega)
    refine ⟨t,(OutputRAM.while_step yes step run).mono ?_,by simpa [List.replicate_succ,List.append_assoc] using bt,fz.trans ft⟩
    change 1+3+(18*base.length+11)+((18*base.length+15)*d+4)≤(18*base.length+15)*(d+1)+4
    rw [Nat.mul_add]; omega

theorem repeat_run (B d : ℕ) (base : List ℕ) (s : Env) (buf : Buffer B base s)
    (dim : s.vars "u"=d) (df : d<B) (space : (d+1)*base.length<B) (vals : ∀ v∈base, v<B) :
    ∃ t, NativeRun B repeatCode s t ((18*base.length+15)*d+9) ∧
      Buffer B (List.replicate (d+1) base).flatten t ∧ t.arrs "guest"=s.arrs "guest" ∧ t.out=s.out := by
  let a := s.setVar "rankCount" base.length
  let b := a.setVar "v" d
  have room := space
  rw [Nat.succ_mul] at room
  have r1 := Lax808846Proofs.Reasoning.Run.assign (x := "rankCount") (var_read buf.1 (by omega : base.length<B))
  have r2 := Lax808846Proofs.Reasoning.Run.assign (x := "v") (var_read (show a.vars "u"=d by simpa [a] using dim) df)
  obtain ⟨t,run,bt,ft⟩ := copies_run B d base [] b
    (by simpa using (buf.setVar "rankCount" _ (by decide)).setVar "v" d (by decide))
    (by simp only [List.append_nil]; omega) (by simp [b,a]) (by simp [b]) df vals
  refine ⟨t,(r1.seq (r2.seq (run.seq Lax808846Proofs.Reasoning.Run.skip))).mono ?_,?_,ft.arrays _ (by decide),ft.output⟩
  · change 2+(2+((18*base.length+15)*d+4+1))≤(18*base.length+15)*d+9; omega
  · simpa [List.replicate_succ] using bt

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Triangle.Machine (layout)

def scale {k n d : ℕ} (v : VectorInstance (2*k) n d) := (vectorCode v).length+2*k+n+d+8

def bound {k n d : ℕ} (a : ℕ) (v : VectorInstance (2*k) n d) :=
  2^wordBits a ((matchingWord v).length+13) + (matchingWord v).length + (scale v+2)^2 + a+40

theorem input_scales {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    2*k < scale v+2 ∧ n < scale v+2 ∧ d < scale v+2 ∧ 2*k*(n*d)<scale v+2 := by
  simp only [scale,code_length]; omega

theorem input_bounds {k n d : ℕ} (a : ℕ) (v : VectorInstance (2*k) n d) :
    let B := bound a v
    2*k<B ∧ n<B ∧ d<B ∧ n*d<B ∧ 2*k*(n*d)<B ∧ 4<B ∧ (matchingWord v).length+15<B ∧
      2^wordBits a ((matchingWord v).length+13)<B ∧ a+1<B := by
  intro B
  obtain ⟨h,nf,df,raw⟩ := input_scales v
  let N := scale v+2
  have pos : 1≤N := by dsimp [N]; omega
  have sq : N≤N^2 := by simpa using Nat.pow_le_pow_right pos (show 1≤2 by decide)
  have nd : n*d≤N^2 := by simpa [pow_two] using Nat.mul_le_mul nf.le df.le
  have upper (c l p : ℕ) : let M := c+l+N^2+p+40
    N^2<M ∧ 4<M ∧ l+15<M ∧ c<M ∧ p+1<M := by dsimp; omega
  have u := upper (2^wordBits a ((matchingWord v).length+13)) (matchingWord v).length a
  exact ⟨h.trans_le (sq.trans u.1.le),nf.trans_le (sq.trans u.1.le),df.trans_le (sq.trans u.1.le),nd.trans_lt u.1,
    raw.trans_le (sq.trans u.1.le),u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2⟩

theorem text_polynomial {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    (matchingWord v).length+15 ≤ 21*(scale v+2)^4 := by
  let N := scale v+2
  obtain ⟨kh,nh,dh,_⟩ := input_scales v
  have hk : k≤N := by dsimp [N]; omega
  have ds : d+1≤N := dh
  have pos : 1≤N := by dsimp [N]; omega
  have p2 := Nat.one_le_pow 2 N pos
  have p4 := Nat.one_le_pow 4 N pos
  have nd := Nat.mul_le_mul nh.le ds
  have field : 2*n*(d+1)+4≤6*N^2 := by change n*(d+1)≤N*N at nd; nlinarith
  have first := Nat.mul_le_mul hk field
  have full := Nat.mul_le_mul ds first
  rw [matching_length]
  change _≤21*N^4
  nlinarith

theorem fits_bound (k a : ℕ) : ∃ H : ℕ, ∀ (n d : ℕ) (v : VectorInstance (2*k) n d),
    layout.FitsWords (bound a v) (wordBits H (scale v)) := by
  let C := 42^(a+1)+a+65
  let D := 4*(a+1)
  obtain ⟨H,fit⟩ := polynomial_layout_fits layout C D
  refine ⟨H,?_⟩
  intro n d v
  let N := scale v+2
  let K := N^D
  have pos : 1≤N := by dsimp [N]; omega
  have kp : 1≤K := Nat.one_le_pow _ _ pos
  have h4 : N^4≤K := Nat.pow_le_pow_right pos (by change 4≤4*(a+1); omega)
  have h2 : N^2≤K := Nat.pow_le_pow_right pos (by change 2≤4*(a+1); omega)
  have txt := text_polynomial v
  change (matchingWord v).length+15≤21*N^4 at txt
  have c := word_capacity_le a ((matchingWord v).length+13)
  have boundWord : 2*((matchingWord v).length+13+2)≤42*N^4 := by omega
  have big := c.trans (Nat.pow_le_pow_left boundWord (a+1))
  rw [mul_pow,←pow_mul] at big
  change 2^wordBits a ((matchingWord v).length+13)≤42^(a+1)*K at big
  apply fit (scale v) (bound a v) ((by decide : 1<40).trans_le (Nat.le_add_left 40 _))
  change _≤(42^(a+1)+a+65)*K
  unfold bound
  change _+_+N^2+a+40≤_
  nlinarith [Nat.mul_le_mul_left a kp]

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Triangle.Machine (NativeRun Buffer Preserved mask_phase)

def tableCode {k n d : ℕ} (v : VectorInstance (2*k) n d) := (materials v).flatMap arenaBytes

theorem table_size {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    (tableCode v).length=k*(2*n*(d+1)+4) := by
  rw [tableCode,←table_bytes]; exact (List.length_map ..).trans (table_length v)

theorem repeated_bytes {k n d : ℕ} (v : VectorInstance (2*k) n d) :
    wordCode (matchingWord v)=(List.replicate (d+1) (tableCode v)).flatten := by
  change ((List.replicate (d+1) (arenaRows (instanceTables v))).flatten.flatten).map Fin.val=_
  rw [repeated_eq,List.map_flatten]
  simp only [List.map_replicate]
  change (List.replicate (d+1) (wordCode (arenaRows (instanceTables v)).flatten)).flatten=_
  rw [table_bytes]; rfl

def sourceCost {k n d : ℕ} (v : VectorInstance (2*k) n d) :=
  300*((matchingWord v).length+(rawBits v).length+d+k+30)

theorem prepare_input {k n d : ℕ} (a : ℕ) (v : VectorInstance (2*k) n d) :
    let B := bound a v
    let xs := wordCode (matchingWord v)
    ∃ t, NativeRun B (prepare k a) (initEnv (fun _ => B) (vectorCode v)) t (sourceCost v) ∧
      Buffer B xs t ∧ t.vars "wordMask"=2^(wordBits a (xs.length+13))-1 ∧
      t.arrs "guest"=List.replicate B 0 ∧ t.out=[] := by
  intro B xs
  let base := tableCode v
  have txt : xs.length=(matchingWord v).length := List.length_map ..
  have enc : xs=(List.replicate (d+1) base).flatten := repeated_bytes v
  have size : xs.length=(d+1)*base.length := by rw [enc,copies_length]
  have baseSize : base.length=k*(2*n*(d+1)+4) := table_size v
  obtain ⟨hf,nf,df,af,rf,hB,room,big,param⟩ := input_bounds a v
  rw [←txt] at room big
  obtain ⟨s,load,raw,init,row,arc,count,dim,guest,out⟩ := ingest_input v B ⟨hf,nf,df,af,rf,by omega⟩
  have baseFit : base.length<B := by have h := room; rw [size,Nat.succ_mul] at h; omega
  obtain ⟨z,go,bz,fz⟩ := send_pairs B n d (materials v) (rawBits v) [] [] [] s
    (by simpa using raw_bytes v) (materials_uniform v) raw init (by simpa [raw_length] using rf)
    (by simpa [base,tableCode] using baseFit) row arc dim count nf hB
  have baseBuf : Buffer B base z := by simpa [base,tableCode] using bz
  have vals (u : ℕ) (mem : u∈base) : u<B := by
    change u∈(materials v).flatMap arenaBytes at mem
    rw [←table_bytes] at mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    have := c.isLt; omega
  obtain ⟨y,rep,bybuf,gy,oy⟩ := repeat_run B d base z baseBuf ((fz.vars _ (by decide)).trans dim)
    df (by rw [←size]; omega) vals
  rw [←enc] at bybuf
  obtain ⟨t,masked,bt,mt,gt,ot⟩ := mask_phase B a y xs bybuf big room param
  have ts : (materials v).length=k := by simp [materials]
  rw [ts] at go
  have joined := load.seq (go.seq (rep.seq masked))
  refine ⟨t,joined.mono ?_,bt,mt,gt.trans (gy.trans ((fz.arrays _ (by decide)).trans guest)),
    ot.trans (oy.trans (fz.output.trans out))⟩
  change 14*(rawBits v).length+16+(pairTime n d*k+1+((18*base.length+15)*d+9+30*(xs.length+17)))≤_
  have bnd : (pairTime n d)*k≤24*base.length+60*k := by
    rw [baseSize]; unfold pairTime; nlinarith [Nat.zero_le (n*k),Nat.zero_le (n*d*k)]
  have expan : xs.length=d*base.length+base.length := by rw [size,Nat.succ_mul]
  change _≤300*((matchingWord v).length+(rawBits v).length+d+k+30)
  rw [←txt]
  nlinarith

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Lax808846.Ram Lax808846Proofs.Compile Lax808846Proofs.Imp Lax808846Proofs.Simulation
open Lax808846Proofs.Machine Expected NativeSegment
open Triangle.Machine (layout setup setup_exec setup_mirror seeded)

theorem tape_bounded {k n d : ℕ} (a : ℕ) (v : VectorInstance (2*k) n d) :
    (initEnv (fun _ => bound a v) (vectorCode v)).InpBounded (bound a v) := by
  obtain ⟨hf,nf,df,_,_,cap,_⟩ := input_bounds a v
  intro x hx
  change x∈(2*k)::n::d::rawBits v at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hf
  rcases List.mem_cons.mp hx with rfl|hx
  · exact nf
  rcases List.mem_cons.mp hx with rfl|hx
  · exact df
  exact (raw_boolean v hx).trans_lt (by omega)

def prepBudget {k n d : ℕ} (v : VectorInstance (2*k) n d) := layout.const*sourceCost v+7

theorem vector_entry {k n d : ℕ} (a : ℕ) (p : BackreferenceMatching.Program) (v : VectorInstance (2*k) n d) {h : ℕ}
    (fit : layout.FitsWords (bound a v) h) :
    let w := matchingWord v
    let z := wordBits a (w.length+13)
    ∃ (L : VirtualProgram.MemoryLayout z h) (j : ℕ) (s : State),
      Prefix (program k a p) h (initState (vectorCode v)) j s ∧ j≤prepBudget v ∧
      VirtualProgram.Aligned L (preparationCode k a).length (initState (wordCode w)) s := by
  intro w z
  let B := bound a v
  let xs := wordCode w
  let code := compile layout (prepare k a) 0
  let pp := code++setup
  have len : xs.length=w.length := List.length_map ..
  obtain ⟨e,⟨t,ht,ev⟩,buf,mask,empty,out⟩ := prepare_input a v
  have fl : Fits pp 0 code := fits_self code setup
  obtain ⟨j,s,budget,run,pc,rep⟩ := compile_correct fit ev (prepare_ok k a) (tape_bounded a v) 0 (initState (vectorCode v)) rfl
    (represents_initState layout (fun _ => B) (vectorCode v)) fl
  have point : s.pc=code.length := by simpa only [code,compile_length,Nat.zero_add] using pc
  have small : 2^z<B := (input_bounds a v).2.2.2.2.2.2.2.1
  have cap : 37<2^h := by have sp := fit.span; change 31+7*(bound a v)≤2^h at sp; have := fit.one_lt; omega
  have maskval : s.mem (layout.varAddr "wordMask")=2^z-1 := by
    rw [rep.vars _ (by decide),mask]; change 2^(wordBits a (xs.length+13))-1=_; rw [len]
  have lenval : s.mem (layout.varAddr "len")=xs.length := (rep.vars _ (by decide)).trans buf.1
  have fetched : fetches (Expected.ordinary pp) s.pc setup := by
    intro j i hit
    have ix := (List.getElem?_eq_some_iff.mp hit).choose
    rw [point,Expected.ordinary,List.getElem?_map]
    change Option.map _ ((code++setup)[code.length+j]?)=_
    rw [List.getElem?_append_right (by omega),show code.length+j-code.length=j by omega,hit]; rfl
  have sr := setup_exec (g := z) s cap maskval lenval
  have sq : ∀ ins∈setup, sequential ins=true := by simp [setup,sequential]
  have r := NativeSegment.Prefix.concat (Expected.prefix_of_run run) (embed setup sq fetched sr)
  have pre : Prefix (program k a p) h (initState (vectorCode v)) (j+setup.length) (seeded h z xs.length s) := r.append_code
  have nz : w.length+13+2<2^z := (scale_fits (w.length+13)).trans_le (Nat.pow_le_pow_right (by decide)
    (by change logFactor _≤(a+1)*logFactor _; simpa using Nat.mul_le_mul_right (logFactor (w.length+13)) (show 1≤a+1 by omega)))
  have val (b : ℕ) (hv : b∈xs) : b<2^z := by obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv; have := c.isLt; omega
  have rel := setup_mirror fit small s e xs rep buf empty out (by omega) val
  refine ⟨_,_,_,pre,?_,rel,?_⟩
  · exact Nat.add_le_add_right (budget.trans (Nat.mul_le_mul_left layout.const ht)) 7
  · have ready := VirtualProgram.seq_pc setup sq sr
    simp only [VirtualProgram.label,initState,Nat.mul_zero,Nat.add_zero]
    rw [ready,point]
    simp [preparationCode,VirtualProgram.ordinary,code]

end BackreferenceMatching.Orthogonal.Machine
end

section
namespace BackreferenceMatching.Expected

open Lax808846.Ram Lax808846Proofs.Machine

theorem Prefix.toReach {p : RandomProgram} {w k : ℕ} {s u : State} (r : Prefix p w s k u) :
    Reach p w s u := by
  induction r with
  | nil => exact .nil _
  | cons hf hs _ ih => exact .cons 0 (by simp [randomStep,hf,hs]) ih

theorem terminal_unit {p : Program} {w : ℕ} {s : State} (halt : step w p s=none) :
    truncatedTime (ordinary p) w 1 s = (terminalCost p s:ℝ) := by
  cases hf : p[s.pc]? with
  | none =>
    have ix := List.getElem?_eq_none_iff.mp hf
    simp [truncatedTime,ordinary,hf,terminalCost,Nat.not_lt.mpr ix]
  | some i =>
    have he : i.effect w s=none := by simpa [step,hf] using halt
    simp [truncatedTime,ordinary,hf,he,terminalCost_of_getElem? hf]

/-- A deterministic program with a bounded expected time really terminates
in that many native instructions. This lets one certified interpreter handle
both deterministic and randomized matching reductions. -/
theorem deterministic_of_expected {p : Program} {w : ℕ} {x : List ℕ} {claim : Prop} {T : ℝ}
    (decision : ExpectedDecision (ordinary p) w x claim T) :
    ∃ k o, RunsTo w p x o k ∧ CorrectBit claim o ∧ (k:ℝ)≤T := by
  have halts : ∃ j s, run w p j (initState x)=some s ∧ step w p s=none := by
    by_contra never
    have runs (j : ℕ) : ∃ s, run w p j (initState x)=some s := by
      induction j with
      | zero => exact ⟨_,rfl⟩
      | succ j ih =>
        obtain ⟨s,rs⟩ := ih
        cases hs : step w p s with
        | none => exact (never ⟨j,s,rs,hs⟩).elim
        | some u =>
          exact ⟨u,by rw [run_add,rs]; simp [run_succ,hs]⟩
    obtain ⟨j,hj⟩ := exists_nat_gt T
    obtain ⟨s,hs⟩ := runs j
    have pre := prefix_of_run hs
    have exactTime := pre.time_add 0
    simp only [Nat.add_zero,truncatedTime,add_zero] at exactTime
    exact (not_lt_of_ge (exactTime ▸ decision.2 j)) hj
  obtain ⟨j,s,hs,ht⟩ := halts
  have pre := prefix_of_run hs
  refine ⟨j+terminalCost p s,s.out,⟨j,s,hs,ht,rfl,rfl⟩,?_,?_⟩
  · exact decision.1 s (from_start.mp pre.toReach) ⟨0,by rwa [ordinary_step]⟩
  · have bound := decision.2 (j+1)
    rw [pre.time_add,terminal_unit ht] at bound
    exact_mod_cast bound

end BackreferenceMatching.Expected
end

section
namespace BackreferenceMatching.VirtualProgram

open Lax808846.Ram

def ordinaryPart : RandomInstr → Instr
  | .ordinary i => i
  | .draw _ => .halt

def decoded (p : RandomProgram) : BackreferenceMatching.Program := p.map ordinaryPart

@[simp] theorem decode_ordinary (p : BackreferenceMatching.Program) : decoded (ordinary p)=p := by
  simp [decoded,ordinary,List.map_map,Function.comp_def,ordinaryPart]

private theorem fragment_ordinary (base pc : ℕ) (i : Instr) :
    ordinary (decoded (fragment base pc (.ordinary i)))=fragment base pc (.ordinary i) := by
  cases i <;> simp only [fragment,decode_ordinary]

private theorem block_ordinary (base pc : ℕ) (i : Instr) :
    ordinary (decoded (block base pc (.ordinary i)))=block base pc (.ordinary i) := by
  have f := fragment_ordinary base pc i
  unfold ordinary decoded at f
  simpa only [block,ordinary,decoded,List.map_append,List.map_replicate,ordinaryPart,f]

private theorem lower_ordinary (base pc : ℕ) (p : BackreferenceMatching.Program) :
    ordinary (decoded (lowerFrom base pc (ordinary p)))=lowerFrom base pc (ordinary p) := by
  induction p generalizing pc with
  | nil => rfl
  | cons i p ih =>
    have h := block_ordinary base pc i
    have t := ih (pc+1)
    change ordinary (decoded (block base pc (.ordinary i)++lowerFrom base (pc+1) (ordinary p)))=_
    unfold ordinary decoded at h t ⊢
    simp only [List.map_append,h,t]; rfl

theorem host_ordinary (before guest : BackreferenceMatching.Program) :
    Expected.ordinary (decoded (hostCode (ordinary before) (ordinary guest)))=hostCode (ordinary before) (ordinary guest) := by
  have h := lower_ordinary (ordinary before).length 0 guest
  unfold ordinary decoded at h
  simp only [hostCode,Expected.ordinary,ordinary,decoded,List.map_append,h,List.map_map,Function.comp_def,ordinaryPart]

end BackreferenceMatching.VirtualProgram
end

section
namespace BackreferenceMatching.Orthogonal.Machine

open Triangle.Machine (layout)

def sizeConstant (k : ℕ) := 100000*(layout.const+1)*(k+1)

theorem construction_size {k n : ℕ} (v : VectorInstance (2*k) n (squareLogDimension n)) :
    let M := (n+2)*(logFactor n)^4
    prepBudget v≤ sizeConstant k*M ∧ (matchingWord v).length+2≤ sizeConstant k*M := by
  intro M
  let L := logFactor n
  have lp : 1≤ L := by simp [L,logFactor]
  have d4 : L^2≤ L^4 := Nat.pow_le_pow_right lp (by decide)
  have pl : 1≤ L^4 := Nat.one_le_pow _ _ lp
  have kg : 1≤ k+1 := by omega
  have mp : 1≤ M := Nat.one_le_of_lt (by dsimp [M]; positivity)
  let S := (k+1)*M
  have sPos : 1≤ S := Nat.one_le_of_lt (by dsimp [S]; positivity)
  have sm : M≤ S := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right M kg
  have sk : k+1≤ S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) mp
  have sd : L^2≤ S := d4.trans ((by change L^4≤ (n+2)*L^4; simpa only [Nat.one_mul] using Nat.mul_le_mul_right (L^4) (show 1≤ n+2 by omega) : L^4≤ M).trans sm)
  have raw : (rawBits v).length≤ 2*S := by
    rw [raw_length]
    change 2*k*(n*L^2)≤ 2*((k+1)*((n+2)*L^4))
    have one := Nat.mul_le_mul (show k≤ k+1 by omega) (Nat.mul_le_mul (show n≤ n+2 by omega) d4)
    nlinarith
  have word : (matchingWord v).length+2≤ 32*S := by simpa [S,M,Nat.mul_assoc] using nearlinear_length v
  have src : sourceCost v≤ 21000*S := by
    change 300*((matchingWord v).length+(rawBits v).length+L^2+k+30)≤ _; omega
  have natbound := Nat.mul_le_mul_left layout.const src
  change layout.const*sourceCost v+7≤ sizeConstant k*M ∧ _
  have re : sizeConstant k*M=100000*(layout.const+1)*S := Nat.mul_assoc (100000*(layout.const+1)) (k+1) M
  rw [re]
  constructor <;> nlinarith [Nat.zero_le (layout.const*S)]

theorem fixed_raise {q : ℕ} (e : Expr q) {r t : ℝ} (h : FixedAlgorithm e r) (le : r≤ t) : FixedAlgorithm e t := by
  obtain ⟨p,a,c,alg⟩ := h
  refine ⟨p,a,c,?_⟩
  intro w
  obtain ⟨j,o,run,ok,bound⟩ := alg w
  refine ⟨j,o,run,ok,bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) w.length] : 1≤ (w.length:ℝ)+2) le) (by positivity)

theorem ov_algorithm {k : ℕ} (hk : 0< k) {r δ : ℝ} (hr : 1≤ r) (hd : 0<δ) (fast : FixedAlgorithm (expression k) r) :
    OVAlgorithm (2*k) squareLogDimension (r+δ) := by
  obtain ⟨p,a,c,alg⟩ := fast
  obtain ⟨H,fit⟩ := fits_bound k a
  obtain ⟨C,cost⟩ := reduction_time (sizeConstant k) 4 (20*c) hr hd
  refine ⟨VirtualProgram.decoded (program k a p),H,C,?_⟩
  intro n v _
  let d := squareLogDimension n
  let w := matchingWord v
  have dp : 0< d := by simp [d,squareLogDimension,logFactor]
  obtain ⟨L,j,s,pre,hj,rel⟩ := vector_entry a p v (fit n d v)
  obtain ⟨time,out,run,good,elapsed⟩ := alg w
  have sim := VirtualProgram.interpret L (preparationCode k a) (VirtualProgram.ordinary p) pre rel (Expected.ordinary_expected run good)
  change ExpectedDecision (program k a p) (wordBits H (scale v)) (vectorCode v) (Matches (expression k) w)
    ((j:ℝ)+20*(time:ℝ)) at sim
  have det : Expected.ordinary (VirtualProgram.decoded (program k a p))=program k a p :=
    VirtualProgram.host_ordinary _ _
  rw [←det] at sim
  obtain ⟨t,o,actual,correct,budget⟩ := Expected.deterministic_of_expected sim
  have eq : Matches (expression k) w ↔ OrthogonalChoice v := matching_iff hk dp v
  rw [eq] at correct
  refine ⟨t,o,actual,correct,budget.trans ?_⟩
  let sz : ℝ := (sizeConstant k:ℝ)*((n:ℝ)+2)*(logFactor n:ℝ)^4
  have bounds := construction_size v
  have prep : (j:ℝ)≤ sz := by dsimp [sz]; rw [mul_assoc]; exact_mod_cast hj.trans bounds.1
  have textSize : (w.length:ℝ)+2≤ sz := by dsimp [sz]; rw [mul_assoc]; exact_mod_cast bounds.2
  have power := Real.rpow_le_rpow (by positivity : 0≤ (w.length:ℝ)+2) textSize (by linarith : 0≤ r)
  calc
    _ ≤ sz+20*((c:ℝ)*sz^r) := add_le_add prep (mul_le_mul_of_nonneg_left
      (elapsed.trans (mul_le_mul_of_nonneg_left power (by positivity))) (by norm_num))
    _ = sz+((20*c:ℕ):ℝ)*sz^r := by push_cast; ring
    _ ≤ _ := cost n

end BackreferenceMatching.Orthogonal.Machine

namespace BackreferenceMatching

theorem theorem_5 (k : ℕ) (hk : 1≤ k) (h : OVHypothesis (2*k)) :
    ∃ (q : ℕ) (e : Expr q), e.variableCount=k ∧ UnboundedUse e ∧
      ∀ ε : ℝ, 0<ε → ¬ FixedAlgorithm e (2*(k:ℝ)-ε) := by
  refine ⟨5,Orthogonal.expression k,Orthogonal.expression_variables k,Orthogonal.expression_unbounded k hk,?_⟩
  intro ε pos fast
  let t := min ε (1/2 : ℝ)
  have tp : 0< t := lt_min pos (by norm_num)
  have t1 : t≤ (1/2:ℝ) := min_le_right .. 
  have tl : t≤ε := min_le_left ..
  have kr : 1≤ (k:ℝ) := by exact_mod_cast hk
  have raised := Orthogonal.Machine.fixed_raise _ fast (by linarith : 2*(k:ℝ)-ε≤ 2*(k:ℝ)-t)
  have ov := Orthogonal.Machine.ov_algorithm hk (r := 2*(k:ℝ)-t) (δ := t/2) (by linarith) (by positivity) raised
  apply h squareLogDimension squareLog_superlogarithmic (t/2) (by positivity)
  convert ov using 1 <;> push_cast <;> ring

end BackreferenceMatching
end

open BackreferenceMatching in
theorem solution (k : ℕ) (hk : 1 ≤ k) (h : OVHypothesis (2 * k)) :
    ∃ (q : ℕ) (e : Expr q), e.variableCount = k ∧ UnboundedUse e ∧
      ∀ ε : ℝ, 0 < ε → ¬ FixedAlgorithm e (2 * (k : ℝ) - ε) :=
  BackreferenceMatching.theorem_5 k hk h
