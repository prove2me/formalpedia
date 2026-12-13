-- Prove2me | solution 1 for SymQStab.Half.highRhoBoundedEq
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-13T00:00:52.134481+00:00
-- url     : https://prove2.me/submissions/25122bf6-7052-48b9-bb7a-21ccec866225

import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_39.hex_3c.Def_QStab_Stage2_Coordinate
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_a5.hex_fc.Thm_SymQStab_Half_Certificate_Duality_CSReduction
import Theorems.hex_ac.hex_06.Thm_SymQStab_Half_Certificate_Duality_Check4
import Theorems.hex_db.hex_bd.Thm_SymQStab_Half_Certificate_Induction_Check3
import Theorems.hex_66.hex_9f.Thm_SymQStab_Half_Certificate_Profile_IsoProfile

/-!
The proof of the geometric-mean invariant is adapted from the Apache-2.0 Lean
formalization of Javanmard, Mirrokni, and Woodruff (arXiv:2612.11578), release
v1.0.0 of `google-research/symmetric-q-stability-lean`, commit
`d891d0d792fccc54fb9d4cd7a61ac6756678141d`, file `YuHalf/Induction/Main.lean`.
The proof uses the released high-correlation certificate modules. The assembly
below identifies the equality cases for the official Prove2Me definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Duality
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Check2
universe u
private theorem inductive_step_pos : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ)
    (hb : QStab.IsBoolean f)
    (hmono : Monotone f)
    (hcPos : -1 < QStab.E f)
    (hcLe : QStab.E f ≤ 0)
    (coord : ι)
    (hxPos : 0 < QStab.fc f {coord})
    (hxCap : QStab.fc f {coord} ≤ QStab.Sec9.bcap (QStab.E f))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hSubMinus : S_iso ((1 + QStab.E (QStab.Sec9.secMinus coord f)) / 2) ≤
      Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) *
                 z_gm d (QStab.Sec9.secMinus coord f)))
    (hSubPlus : S_iso ((1 + QStab.E (QStab.Sec9.secPlus coord f)) / 2) ≤
      Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) *
                 z_gm d (QStab.Sec9.secPlus coord f))), S_iso ((1 + QStab.E f) / 2) < Real.sqrt (y_gm d f * z_gm d f)) := SymQStab.Half.Certificate.Duality_Check4
private theorem E_fDual : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (f : (ι → Bool) → ℝ), QStab.E (fDual f) = -QStab.E f) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.1
private theorem y_gm_fDual : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (d : ℝ) (f : (ι → Bool) → ℝ), y_gm d (fDual f) = z_gm d f) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.1
private theorem z_gm_fDual : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (d : ℝ) (f : (ι → Bool) → ℝ), z_gm d (fDual f) = y_gm d f) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.2.1
private theorem isBoolean_fDual : (∀ {ι : Type u}, ∀ {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), QStab.IsBoolean (fDual f)) := SymQStab.Half.Certificate.Duality_CSReduction.1
private theorem monotone_fDual : (∀ {ι : Type u}, ∀ {f : (ι → Bool) → ℝ} (hm : Monotone f), Monotone (fDual f)) := SymQStab.Half.Certificate.Duality_CSReduction.2.1
private theorem y_gm_nonneg : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), 0 ≤ y_gm d f) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.2.2.1
private theorem z_gm_nonneg : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), 0 ≤ z_gm d f) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.2.2.2.1
private theorem yz_avg_eq_D : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f), QStab.E (fun x => QStab.Spec.D (QStab.T (1 - 2 * d) f x)) - QStab.Spec.D (1 - 2 * d) =
      (s_real d / 2) * ((y_gm d f + z_gm d f) / 2 - 1)) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.2.2.2.2.1
end YuHalf.Duality

namespace YuHalf.Induction
open YuHalf.Cert
open YuHalf.Cert.Check3Eval
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality
universe u
private theorem base_case_le_three : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f)
    (hcard : (QStab.Sec9.activeSet f).card ≤ 3), S_iso ((1 + QStab.E f) / 2) ≤ Real.sqrt (y_gm d f * z_gm d f) ∧
    (Real.sqrt (y_gm d f * z_gm d f) = S_iso ((1 + QStab.E f) / 2) →
      QStab.Sec9.IsConst f ∨ QStab.IsDictator f)) := SymQStab.Half.Certificate.Induction_Check3
end YuHalf.Induction

namespace YuHalf.Profile
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
private theorem S_iso_half : (S_iso (1 / 2) = 1) := SymQStab.Half.Certificate.Profile_IsoProfile.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem S_iso_symm : (∀ (c : ℝ), S_iso (1 - c) = S_iso c) := SymQStab.Half.Certificate.Profile_IsoProfile.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end YuHalf.Profile

namespace YuHalf.Duality
private theorem sqrt_yz_le_avg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (y * z) ≤ (y + z) / 2 := by
  have hsq : 0 ≤ (Real.sqrt y - Real.sqrt z) ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul hy]
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz
  linarith

end YuHalf.Duality

namespace YuHalf.Induction

open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality

universe u

private lemma update_comp_not {ι : Type u} [DecidableEq ι] (x : ι → Bool) (i : ι) (b : Bool) :
    (fun j => !(Function.update x i b j)) = Function.update (fun j => !x j) i (!b) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma isActive_fDual_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (i : ι) :
    QStab.Sec9.IsActive (fDual g) i ↔ QStab.Sec9.IsActive g i := by
  unfold QStab.Sec9.IsActive fDual
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => !x j, ?_⟩
    rw [update_comp_not x i true, update_comp_not x i false] at hx
    simp only [Bool.not_true, Bool.not_false] at hx
    exact fun h => hx (congr_arg Neg.neg h.symm)
  · rintro ⟨x, hx⟩
    refine ⟨fun j => !x j, ?_⟩
    rw [update_comp_not (fun j => !x j) i true, update_comp_not (fun j => !x j) i false]
    have hnx : (fun j => !(!x j)) = x := by funext j; simp
    rw [hnx]
    simp only [Bool.not_true, Bool.not_false]
    intro h; apply hx; linarith

private lemma activeSet_fDual {ι : Type u} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    QStab.Sec9.activeSet (fDual g) = QStab.Sec9.activeSet g := by
  classical
  ext i
  simp only [QStab.Sec9.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact isActive_fDual_iff g i

private lemma strict_of_ge_four_le_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {g : (ι → Bool) → ℝ} (hg : QStab.IsBoolean g) (hmono : Monotone g)
    (h4 : 4 ≤ (QStab.Sec9.activeSet g).card) (hEg_le : QStab.E g ≤ 0)
    (hih : ∀ h : (ι → Bool) → ℝ, (QStab.Sec9.activeSet h).card < (QStab.Sec9.activeSet g).card →
      QStab.IsBoolean h → Monotone h →
      S_iso ((1 + QStab.E h) / 2) ≤ Real.sqrt (y_gm d h * z_gm d h)) :
    S_iso ((1 + QStab.E g) / 2) < Real.sqrt (y_gm d g * z_gm d g) := by
  obtain ⟨coord, hcoord, hxPos, hxCap, _, _⟩ :=
    QStab.Sec9.exists_active_coord_le_bcap hg hmono h4
  have hlt1 : |QStab.E g| < 1 := by
    have hcap := hxCap.trans (QStab.Sec9.bcap_le_one_sub_abs (QStab.E g))
    linarith
  have hcPos : -1 < QStab.E g := (abs_lt.mp hlt1).1
  obtain ⟨hcardM, hcardP⟩ := QStab.Sec9.card_activeSet_sec_lt hcoord
  have hSubM := hih (QStab.Sec9.secMinus coord g) hcardM
    (QStab.Sec9.isBoolean_secMinus coord hg) (QStab.Sec9.monotone_secMinus coord hmono)
  have hSubP := hih (QStab.Sec9.secPlus coord g) hcardP
    (QStab.Sec9.isBoolean_secPlus coord hg) (QStab.Sec9.monotone_secPlus coord hmono)
  exact inductive_step_pos g hg hmono hcPos hEg_le coord hxPos hxCap hd0 hd1 hSubM hSubP

/-- **Theorem 7.2 (`gm_invariant_monotone`):** Inductive geometric-mean inequality with strictness
for all monotone Boolean functions on any finite hypercube `ι → Bool` and all `d ∈ (0, 1/20]`. -/
theorem gm_invariant_monotone {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {g : (ι → Bool) → ℝ} (hg : QStab.IsBoolean g) (hmono : Monotone g) :
    S_iso ((1 + QStab.E g) / 2) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
    (Real.sqrt (y_gm d g * z_gm d g) = S_iso ((1 + QStab.E g) / 2) →
      QStab.Sec9.IsConst g ∨ QStab.IsDictator g) := by
  suffices H : ∀ n : ℕ, ∀ g : (ι → Bool) → ℝ, (QStab.Sec9.activeSet g).card = n →
      QStab.IsBoolean g → Monotone g →
      S_iso ((1 + QStab.E g) / 2) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
      (Real.sqrt (y_gm d g * z_gm d g) = S_iso ((1 + QStab.E g) / 2) →
        QStab.Sec9.IsConst g ∨ QStab.IsDictator g) from
    H (QStab.Sec9.activeSet g).card g rfl hg hmono
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro g hcard hgB hgM
  by_cases h3 : n ≤ 3
  · rw [← hcard] at h3
    exact base_case_le_three hd0 hd1 hgB hgM h3
  · have h4 : 4 ≤ (QStab.Sec9.activeSet g).card := by omega
    have hlt : S_iso ((1 + QStab.E g) / 2) < Real.sqrt (y_gm d g * z_gm d g) := by
      rcases le_or_gt (QStab.E g) 0 with hle0 | hgt0
      · exact strict_of_ge_four_le_zero hd0 hd1 hgB hgM h4 hle0 fun h hh hB hM =>
          (ih (QStab.Sec9.activeSet h).card (hcard ▸ hh) h rfl hB hM).1
      · have hcardD : (QStab.Sec9.activeSet (fDual g)).card = (QStab.Sec9.activeSet g).card := by
          rw [activeSet_fDual]
        have h4D : 4 ≤ (QStab.Sec9.activeSet (fDual g)).card := by omega
        have hED_le : QStab.E (fDual g) ≤ 0 := by
          rw [E_fDual]; linarith
        have hltD := strict_of_ge_four_le_zero hd0 hd1
          (isBoolean_fDual hgB) (monotone_fDual hgM) h4D hED_le fun h hh hB hM =>
            (ih (QStab.Sec9.activeSet h).card (by omega) h rfl hB hM).1
        have hSL : S_iso ((1 + QStab.E (fDual g)) / 2) = S_iso ((1 + QStab.E g) / 2) := by
          rw [E_fDual, show (1 + -QStab.E g) / 2 = 1 - (1 + QStab.E g) / 2 by ring, S_iso_symm]
        rw [hSL, y_gm_fDual, z_gm_fDual, mul_comm] at hltD
        exact hltD
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩

end YuHalf.Induction

namespace SymQStab.Half.HighRhoEquality

open SymQStab.Spec
open YuHalf.Kernel YuHalf.Profile YuHalf.Duality

private theorem objective_eq {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit ρ f = QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) - QStab.Spec.D |ρ| := by
  change QStab.Spec.deficit ρ f = _
  rw [QStab.Spec.deficit, QStab.spec_expect_eq]
  simp_rw [QStab.spec_noiseOp_eq]

private theorem objective_abs {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) =
      QStab.E (fun x => QStab.Spec.D (QStab.T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · rw [abs_of_nonneg hρ]
  · rw [abs_of_neg hρ]
    have hT (x : Fin N → Bool) : QStab.T ρ f x = QStab.T (-ρ) f (fun i => !x i) := by
      simpa only [neg_neg] using QStab.T_neg (-ρ) f x
    simp_rw [hT]
    exact QStab.E_comp_not (fun x => QStab.Spec.D (QStab.T (-ρ) f x))

private theorem dictator_objective {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : QStab.IsDictator f) (ρ : ℝ) :
    QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) = QStab.Spec.D |ρ| := by
  have hpoint (x : Fin N → Bool) : QStab.Spec.D (QStab.T ρ f x) = QStab.Spec.D |ρ| := by
    obtain ⟨i, hi | hi⟩ := hf
    · have he : f = fun y => QStab.sgn (y i) := funext hi
      rw [he, QStab.T_sgn, QStab.D_abs]
      cases x i <;> simp [QStab.sgn, QStab.D_neg]
    · have he : f = fun y => (-1 : ℝ) * QStab.sgn (y i) := funext fun y => by rw [hi]; ring
      rw [he, QStab.T_smul, QStab.T_sgn, QStab.D_abs]
      cases x i <;> simp [QStab.sgn, QStab.D_neg]
  simp_rw [hpoint]
  exact QStab.E_const _

private theorem dictator_of_compression {N : ℕ} {f g : (Fin N → Bool) → ℝ} {m : Fin N → Bool}
    (hm : ∀ x, g x = f (QStab.reflectMask m x)) (hg : QStab.IsDictator g) :
    QStab.IsDictator f := by
  have hf (x : Fin N → Bool) : f x = g (QStab.reflectMask m x) := by
    simpa only [QStab.reflectMask_reflectMask] using (hm (QStab.reflectMask m x)).symm
  obtain ⟨i, hi | hi⟩ := hg <;> refine ⟨i, ?_⟩
  · cases hmi : m i
    · exact Or.inl fun x => by rw [hf x, hi]; cases hxi : x i <;> simp [QStab.reflectMask, hmi, hxi]
    · exact Or.inr fun x => by rw [hf x, hi]; cases hxi : x i <;> simp [QStab.reflectMask, hmi, hxi, QStab.sgn]
  · cases hmi : m i
    · exact Or.inr fun x => by rw [hf x, hi]; cases hxi : x i <;> simp [QStab.reflectMask, hmi, hxi]
    · exact Or.inl fun x => by rw [hf x, hi]; cases hxi : x i <;> simp [QStab.reflectMask, hmi, hxi, QStab.sgn]

private theorem boolean_lower_bound_and_equality
    (invariant : ∀ {N : ℕ} {d : ℝ}, 0 < d → d ≤ 1 / 20 →
      ∀ {g : (Fin N → Bool) → ℝ}, QStab.IsBoolean g → Monotone g →
        S_iso ((1 + QStab.E g) / 2) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
        (Real.sqrt (y_gm d g * z_gm d g) = S_iso ((1 + QStab.E g) / 2) →
          QStab.Sec9.IsConst g ∨ QStab.IsDictator g))
    {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : QStab.E f = 0) (hf : QStab.IsBoolean f)
    (hlo : 9 / 10 ≤ |ρ|) (hhi : |ρ| < 1) :
    QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) ∧
      (QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) = QStab.Spec.D |ρ| →
        QStab.IsDictator f) := by
  rw [objective_abs]
  have hpos : 0 < |ρ| := by linarith
  let d := (1 - |ρ|) / 2
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 1 / 20 := by dsimp [d]; linarith
  have hdρ : 1 - 2 * d = |ρ| := by dsimp [d]; ring
  obtain ⟨g, hg, hgmono, hgEf, hcompress, hreflect⟩ := QStab.compression_main hf hpos.le hhi.le
  have hgE : QStab.E g = 0 := hgEf.trans hbal
  have hS : S_iso ((1 + QStab.E g) / 2) = 1 := by rw [hgE, add_zero, S_iso_half]
  obtain ⟨hgm, hgm_eq⟩ := invariant hd0 hd1 hg hgmono
  rw [hS] at hgm hgm_eq
  have havg := sqrt_yz_le_avg (y_gm_nonneg hd0 hd1 hg) (z_gm_nonneg hd0 hd1 hg)
  have hscale : 0 < s_real d / 2 := by
    exact div_pos (s_real_pos hd0 (by linarith)) (by norm_num)
  have hidentity := yz_avg_eq_D hd0 hd1 hg
  rw [hdρ] at hidentity
  have hmonotone : QStab.Spec.D |ρ| ≤ QStab.E (fun x => QStab.Spec.D (QStab.T |ρ| g x)) := by
    apply sub_nonneg.mp
    rw [hidentity]
    exact mul_nonneg hscale.le (sub_nonneg.mpr (hgm.trans havg))
  refine ⟨hmonotone.trans hcompress, fun hEq => ?_⟩
  have hcompressed_eq := le_antisymm (hEq ▸ hcompress) hmonotone
  rw [hcompressed_eq, sub_self, eq_comm, mul_eq_zero, or_iff_right hscale.ne', sub_eq_zero] at hidentity
  have hgDict := hgm_eq (le_antisymm (havg.trans_eq hidentity) hgm)
  rcases hgDict with hc | hdict
  · let x₀ : Fin N → Bool := fun _ => false
    have hconst : g = fun _ => g x₀ := funext fun x => hc x x₀
    have hzero : g x₀ = 0 := by
      calc
        g x₀ = QStab.E g := by rw [hconst, QStab.E_const]
        _ = 0 := hgE
    rcases hg x₀ with h | h <;> linarith
  · obtain ⟨m, hm⟩ := hreflect hpos hhi (hcompressed_eq.trans hEq.symm)
    exact dictator_of_compression hm hdict

private theorem dim_zero_strict (f : (Fin 0 → Bool) → ℝ) (hbal : QStab.E f = 0)
    {ρ : ℝ} (hlo : 9 / 10 ≤ |ρ|) (hhi : |ρ| < 1) :
    QStab.Spec.D |ρ| < QStab.E (fun x => QStab.Spec.D (QStab.T ρ f x)) := by
  have hf0 : f = fun _ => 0 := by
    funext x
    have hx : QStab.E f = f x := by
      simp only [QStab.E, Fintype.card_fin, pow_zero, div_one, Fintype.sum_unique]
      exact congrArg f (Subsingleton.elim _ _)
    exact hx.symm.trans hbal
  simp only [hf0, QStab.T_const, QStab.E_const]
  have hpos : 0 < |ρ| := by linarith
  have hnonneg : 0 ≤ 1 - |ρ| ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - |ρ| by linarith) (show 0 ≤ 1 + |ρ| by positivity)]
  have hinner : Real.sqrt (1 - |ρ| ^ 2) < Real.sqrt 1 :=
    Real.sqrt_lt_sqrt hnonneg (by nlinarith [mul_pos hpos hpos])
  unfold QStab.Spec.D
  apply Real.sqrt_lt_sqrt (by positivity)
  simpa using add_lt_add_left hinner 1

end SymQStab.Half.HighRhoEquality

open SymQStab.Spec SymQStab.Half.HighRhoEquality in
open YuHalf.Kernel YuHalf.Profile YuHalf.Duality in
private theorem equality_of_invariant
    (invariant : ∀ {N : ℕ} {d : ℝ}, 0 < d → d ≤ 1 / 20 →
      ∀ {g : (Fin N → Bool) → ℝ}, QStab.IsBoolean g → Monotone g →
        S_iso ((1 + QStab.E g) / 2) ≤ Real.sqrt (y_gm d g * z_gm d g) ∧
        (Real.sqrt (y_gm d g * z_gm d g) = S_iso ((1 + QStab.E g) / 2) →
          QStab.Sec9.IsConst g ∨ QStab.IsDictator g)) : HalfHighRhoBoundedEq := by
  intro N f ρ hbal hf hlo hhi
  change deficit ρ f = 0 ↔ QStab.Spec.IsDictator f
  rw [objective_eq, sub_eq_zero, QStab.spec_isDictator_iff]
  refine ⟨fun heq => ?_, fun hdict => dictator_objective hdict ρ⟩
  have hbalE := (QStab.spec_isBalanced_iff f).mp hbal
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact False.elim ((dim_zero_strict f hbalE hlo hhi).ne' heq)
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_cases hB : QStab.IsBoolean f
    · exact (boolean_lower_bound_and_equality (@invariant) hbalE hB hlo hhi).2 heq
    · have hρ0 : ρ ≠ 0 := abs_pos.mp (by linarith)
      have hstrict := QStab.hull_strict hhi.le hρ0
        (fun _ hg hEg => (boolean_lower_bound_and_equality (@invariant) hEg hg hlo hhi).1)
        hf hbalE hB
      exact False.elim (hstrict.ne' heq)

open SymQStab.Spec in
theorem solution : HalfHighRhoBoundedEq := by
  apply equality_of_invariant
  intro N d hd0 hd1 g hg hmono
  exact YuHalf.Induction.gm_invariant_monotone hd0 hd1 hg hmono
