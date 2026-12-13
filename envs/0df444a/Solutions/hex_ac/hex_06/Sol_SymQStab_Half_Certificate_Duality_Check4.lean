-- Prove2me | solution 1 for SymQStab.Half.Certificate.Duality_Check4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:58:44.428583+00:00
-- url     : https://prove2.me/submissions/ef56191b-942f-4afc-b06f-991345dcfded


/-
Copyright 2026 Google LLC.
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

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
import Theorems.hex_a5.hex_fc.Thm_SymQStab_Half_Certificate_Duality_CSReduction
import Theorems.hex_4f.hex_d4.Thm_SymQStab_Half_Certificate_Duality_Check4Helpers
import Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
import Theorems.hex_62.hex_23.Thm_SymQStab_Half_Certificate_Profile_Check1
import Theorems.hex_66.hex_9f.Thm_SymQStab_Half_Certificate_Profile_IsoProfile
import Theorems.hex_9c.hex_a2.Thm_SymQStab_Half_Certificate_check4Bands
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality
universe u

namespace YuHalf.Duality.Check4Helpers
open Classical
open Filter Topology
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality
private theorem C4BandHolds_sound : (∀ {b : BandSpec} (hb : b.Valid) (hBand : C4BandHolds b)
    {c x : ℝ} (hc0 : 1 / 512 ≤ c) (hc1 : c ≤ 1 / 2)
    (hxLo : S_iso c / 500 ≤ x)
    (hxHi : x ≤ if c ≤ 1 / 16 then 2 * c else if c ≤ 5 / 16 then c + 1 / 16 else 3 / 8), let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
      0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
      0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
      0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
      S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) + cs_C0 b t1 t2 * x ∧
      S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) + cs_C0 b t1 t2 * x) := SymQStab.Half.Certificate.Duality_Check4Helpers
end YuHalf.Duality.Check4Helpers

namespace YuHalf.Duality
open YuHalf.Cert.KernelEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Check2
private theorem cs_gm_pairing_at_s : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast (by rfl))).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t1 (s_real d))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t2 (s_real d))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t1 (s_real d))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR t2 (s_real d)), let b := allBands.get (iB.cast (by rfl))
    let x := QStab.fc f {coord}
    let s := s_real d
    cs_A b t1 t2 s * uPlus + cs_B b t1 t2 s * uMinus + cs_C0 b t1 t2 * x ≤
      Real.sqrt (y_gm d f * z_gm d f)) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.2.2.2.2.2.1
private theorem cs_gm_pairing_bound : (∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (iB : Fin 19) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    (hdLo : (allBands.get (iB.cast (by rfl))).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (iB.cast (by rfl))).dHiR)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f) (coord : ι)
    {uPlus uMinus : ℝ} (huP0 : 0 ≤ uPlus) (huM0 : 0 ≤ uMinus)
    (huP : uPlus ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) * z_gm d (QStab.Sec9.secPlus coord f)))
    (huM : uMinus ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) * z_gm d (QStab.Sec9.secMinus coord f)))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Set.Ico (0 : ℝ) 1) (ht2 : t2 ∈ Set.Ico (0 : ℝ) 1)
    (hc1_1 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t1 (s_real (allBands.get (iB.cast (by rfl))).dHiR))
    (hc1_2 : 0 < cs_c1 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t2 (s_real (allBands.get (iB.cast (by rfl))).dHiR))
    (hc2_1 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t1 (s_real (allBands.get (iB.cast (by rfl))).dLoR))
    (hc2_2 : 0 < cs_c2 (allBands.get (iB.cast (by rfl))).alR
                       (allBands.get (iB.cast (by rfl))).muR
                       (allBands.get (iB.cast (by rfl))).lamR
                       t2 (s_real (allBands.get (iB.cast (by rfl))).dLoR)), let b := allBands.get (iB.cast (by rfl))
    let x := QStab.fc f {coord}
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    min (cs_A b t1 t2 sLo * uPlus + cs_B b t1 t2 sLo * uMinus + cs_C0 b t1 t2 * x)
        (cs_A b t1 t2 sHi * uPlus + cs_B b t1 t2 sHi * uMinus + cs_C0 b t1 t2 * x) ≤
      Real.sqrt (y_gm d f * z_gm d f)) := SymQStab.Half.Certificate.Duality_CSReduction.2.2.2.2.2.2.2.2.2
end YuHalf.Duality

namespace YuHalf.Profile
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check1Eval
open YuHalf.Kernel
private theorem S_iso_nonneg : (∀ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1), 0 ≤ S_iso c) := SymQStab.Half.Certificate.Profile_IsoProfile.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem check1_half_collar_band : (∀ (i : Fin 19) {s c x : ℝ}, let b := allBands.get (i.cast (by rfl))
    0 ≤ s → s ≤ s_real b.dHiR →
    0 < c → c ≤ 1 / 512 →
    0 < x → x ≤ 2 * c →
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) ∧
      0 < cs_c2 b.alR b.muR b.lamR t 0 ∧
      S_iso c < Phi_sym_real b t s c x) := SymQStab.Half.Certificate.Profile_Check1.2
private theorem check1_small_x_band : (∀ (i : Fin 19) {s c x : ℝ}, let b := allBands.get (i.cast (by rfl))
    0 ≤ s → s ≤ s_real b.dHiR →
    1 / 512 ≤ c → c ≤ 1 / 2 →
    0 < x → x ≤ S_iso c / 500 →
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) ∧
      0 < cs_c2 b.alR b.muR b.lamR t 0 ∧
      S_iso c < Phi_sym_real b t s c x) := SymQStab.Half.Certificate.Profile_Check1.1
end YuHalf.Profile

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem allBands_cover : (∀ {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20), ∃ i : Fin 19,
      let b := allBands.get (i.cast (by rfl))
      b.dLoR ≤ d ∧ d ≤ b.dHiR) := SymQStab.Half.Certificate.Kernel_Check0.2.2.1
private theorem allBands_length : (allBands.length = 19) := SymQStab.Half.Certificate.Kernel_Check0.1
private theorem band_valid : (∀ (i : Fin 19), (allBands.get (i.cast (by rfl))).Valid) := SymQStab.Half.Certificate.Kernel_Check0.2.1
end YuHalf.Kernel

namespace YuHalf.Cert
private theorem all_check4_bands : (∀ (i : Fin 19), YuHalf.Cert.Check4Eval.C4BandHolds (YuHalf.Cert.KernelEval.allBands.get (i.cast rfl))) := SymQStab.Half.Certificate.check4Bands
end YuHalf.Cert

namespace YuHalf.Duality

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile


/-! ## Soundness of 2-Axis Algebraic Tree & Cover (`evalC4Tree` / `C4Cover`) -/

def Box2 (cA cB thA thB : B) (c th : ℝ) : Prop :=
  (cA.lbOf ≤ c ∧ c ≤ cB.ubOf) ∧ (thA.lbOf ≤ th ∧ th ≤ thB.ubOf)

theorem evalC4Tree_sound {leafFn : B → B → B → B → Nat → Nat → Bool}
    {P : ℝ → ℝ → Prop}
    {cA cB thA thB : B} {t : C4Tree}
    (hEval : evalC4Tree leafFn cA cB thA thB t = true)
    (hLeaf : ∀ xA xB tA tB u1N u2N c th,
      leafFn xA xB tA tB u1N u2N = true →
      Box2 xA xB tA tB c th → P c th) :
    ∀ c th, Box2 cA cB thA thB c th → P c th := by
  induction t generalizing cA cB thA thB with
  | lf u1N u2N =>
    intro c th hBox
    exact hLeaf cA cB thA thB u1N u2N c th hEval hBox
  | spC l r ihL ihR =>
    simp only [evalC4Tree, band_eq_true_iff] at hEval
    intro c th ⟨⟨hcA, hcB⟩, hth⟩
    rcases B.midPt_split hcA hcB with hm | hm
    · exact ihL hEval.1 c th ⟨hm, hth⟩
    · exact ihR hEval.2 c th ⟨hm, hth⟩
  | spT l r ihL ihR =>
    simp only [evalC4Tree, band_eq_true_iff] at hEval
    intro c th ⟨hc, ⟨htA, htB⟩⟩
    rcases B.midPt_split htA htB with hm | hm
    · exact ihL hEval.1 c th ⟨hc, hm⟩
    · exact ihR hEval.2 c th ⟨hc, hm⟩

theorem C4Cover_sound {leafFn : B → B → B → B → Nat → Nat → Bool}
    {P : ℝ → ℝ → Prop}
    {cA cB thA thB : B}
    (hCov : C4Cover leafFn cA cB thA thB)
    (hLeaf : ∀ xA xB tA tB u1N u2N c th,
      leafFn xA xB tA tB u1N u2N = true →
      Box2 xA xB tA tB c th → P c th) :
    ∀ c th, Box2 cA cB thA thB c th → P c th := by
  induction hCov with
  | tree t hEval => exact evalC4Tree_sound hEval hLeaf
  | spC _ _ ihL ihR =>
    intro c th ⟨⟨hcA, hcB⟩, hth⟩
    rcases B.midPt_split hcA hcB with hm | hm
    · exact ihL c th ⟨hm, hth⟩
    · exact ihR c th ⟨hm, hth⟩
  | spT _ _ ihL ihR =>
    intro c th ⟨hc, ⟨htA, htB⟩⟩
    rcases B.midPt_split htA htB with hm | hm
    · exact ihL c th ⟨hc, hm⟩
    · exact ihR c th ⟨hc, hm⟩

/-! ## Theorem 6.2: Compact 2D Cauchy–Schwarz Inequality Across All 19 Bands -/

theorem bcap_piecewise {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
  QStab.Sec9.bcap (2 * c - 1) =
    if c ≤ 1 / 16 then 2 * c
    else if c ≤ 5 / 16 then c + 1 / 16
    else 3 / 8 := by
  let _ := hc0
  unfold QStab.Sec9.bcap
  have habs : |2 * c - 1| = 1 - 2 * c := by rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]
  split_ifs with h1 h2
  · rw [min_eq_right]
    · linarith
    · rw [min_eq_right (by linarith)]; linarith
  · rw [min_eq_left]
    · rw [min_eq_right (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; linarith
  · rw [min_eq_left]
    · exact min_eq_left (by linarith)
    · rw [min_eq_left (by linarith)]; linarith

/-- **Theorem 6.2 (`check4_band_pos`)**: Certified strict positivity on `[1/512, 1/2] × [S_iso c / 500, bcap (2c - 1)]`. -/
theorem check4_band_pos (iB : Fin 19) {c x : ℝ}
    (hc0 : 1 / 512 ≤ c) (hc1 : c ≤ 1 / 2)
    (hxLo : S_iso c / 500 ≤ x) (hxHi : x ≤ QStab.Sec9.bcap (2 * c - 1)) :
    let b := allBands.get (iB.cast allBands_length.symm)
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
      0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
      0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
      0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
      S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) + cs_C0 b t1 t2 * x ∧
      S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) + cs_C0 b t1 t2 * x := by
  have hbValid : (allBands.get (iB.cast allBands_length.symm)).Valid := band_valid iB
  have hBand : C4BandHolds (allBands.get (iB.cast allBands_length.symm)) := all_check4_bands iB
  rw [bcap_piecewise (by linarith only [hc0]) hc1] at hxHi
  exact Check4Helpers.C4BandHolds_sound hbValid hBand hc0 hc1 hxLo hxHi

/-! ## Unified Inductive Step Across All `(c, x)` (`0 < c ≤ 1/2`, `0 < x ≤ bcap(2c - 1)`) -/

theorem inductive_step_pos {ι : Type u} [Fintype ι] [DecidableEq ι]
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
                 z_gm d (QStab.Sec9.secPlus coord f))) :
    S_iso ((1 + QStab.E f) / 2) < Real.sqrt (y_gm d f * z_gm d f) := by
  let c := (1 + QStab.E f) / 2
  let x := QStab.fc f {coord}
  have hc_pos : 0 < c := by change 0 < (1 + QStab.E f) / 2; linarith only [hcPos]
  have hc_hi : c ≤ 1 / 2 := by change (1 + QStab.E f) / 2 ≤ 1 / 2; linarith only [hcLe]
  have hEf : QStab.E f = 2 * c - 1 := by dsimp only [c]; ring
  have hxCap' : x ≤ QStab.Sec9.bcap (2 * c - 1) := by rwa [← hEf]
  have hbcap_bounds : QStab.Sec9.bcap (2 * c - 1) ≤ 2 * c ∧
      QStab.Sec9.bcap (2 * c - 1) ≤ 3 / 8 := by
    rw [bcap_piecewise hc_pos.le hc_hi]
    split_ifs with h1 h2
    · exact ⟨le_rfl, by linarith only [h1]⟩
    · exact ⟨by linarith only [h1], by linarith only [h2]⟩
    · exact ⟨by linarith only [h2], le_rfl⟩
  have hx_le_2c : x ≤ 2 * c := hxCap'.trans hbcap_bounds.1
  have hx_le_38 : x ≤ 3 / 8 := hxCap'.trans hbcap_bounds.2
  have hSP_nn : 0 ≤ S_iso (c + x / 2) :=
    S_iso_nonneg (by linarith only [hc_pos, hxPos]) (by linarith only [hc_hi, hx_le_38])
  have hSM_nn : 0 ≤ S_iso (c - x / 2) :=
    S_iso_nonneg (by linarith only [hx_le_2c]) (by linarith only [hc_hi, hxPos])
  obtain ⟨hEm, hEp⟩ := QStab.Sec9.E_secMinus_and_secPlus coord f
  have hargM : (1 + QStab.E (QStab.Sec9.secMinus coord f)) / 2 = c - x / 2 := by
    rw [hEm]; dsimp only [c, x]; ring
  have hargP : (1 + QStab.E (QStab.Sec9.secPlus coord f)) / 2 = c + x / 2 := by
    rw [hEp]; dsimp only [c, x]; ring
  have huM : S_iso (c - x / 2) ≤ Real.sqrt (y_gm d (QStab.Sec9.secMinus coord f) *
      z_gm d (QStab.Sec9.secMinus coord f)) := by rwa [← hargM]
  have huP : S_iso (c + x / 2) ≤ Real.sqrt (y_gm d (QStab.Sec9.secPlus coord f) *
      z_gm d (QStab.Sec9.secPlus coord f)) := by rwa [← hargP]
  obtain ⟨iB, hdLo, hdHi⟩ := allBands_cover hd0 hd1
  let bSpec := allBands.get (iB.cast allBands_length.symm)
  have hbValid : bSpec.Valid := band_valid iB
  let s := s_real d
  have hs_pos : 0 < s := s_real_pos hd0 (by linarith only [hd1])
  have hs_le_sHi : s ≤ s_real bSpec.dHiR := by
    have hd0' := hbValid.dLo_nonneg
    have hdlt' := hbValid.dLo_lt_dHi
    have hdmax' := hbValid.dHi_le_max
    have hd_mem : d ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hd0.le, by linarith only [hd1]⟩
    have hdHi_mem : bSpec.dHiR ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith only [hd0', hdlt'], by linarith only [hdmax']⟩
    exact s_real_strictMonoOn.monotoneOn hd_mem hdHi_mem hdHi
  have hSymBridge : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 bSpec.alR bSpec.muR bSpec.lamR t (s_real bSpec.dHiR) →
      0 < cs_c2 bSpec.alR bSpec.muR bSpec.lamR t 0 →
      S_iso c < Phi_sym_real bSpec t s c x →
      S_iso c < Real.sqrt (y_gm d f * z_gm d f) := by
    intro t ht hc1_hi hc2_0 hPhi
    have hcL_pos : (0 : ℝ) < 4 * cL_real := by unfold cL_real; norm_num
    have hc0_nn : 0 ≤ cs_c0 bSpec.muR bSpec.lamR t := by unfold cs_c0; positivity
    have hc1_s : 0 < cs_c1 bSpec.alR bSpec.muR bSpec.lamR t s := by
      have hmul : (s / (4 * cL_real)) * cs_c0 bSpec.muR bSpec.lamR t ≤
          (s_real bSpec.dHiR / (4 * cL_real)) * cs_c0 bSpec.muR bSpec.lamR t :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs_le_sHi hcL_pos.le) hc0_nn
      unfold cs_c1 at hc1_hi ⊢
      linarith only [hc1_hi, hmul]
    have hc2_s : 0 < cs_c2 bSpec.alR bSpec.muR bSpec.lamR t s := by
      have hmul : 0 ≤ (s / (4 * cL_real)) * cs_c0 bSpec.muR bSpec.lamR t :=
        mul_nonneg (div_nonneg hs_pos.le hcL_pos.le) hc0_nn
      have h0 : (0 / (4 * cL_real)) * cs_c0 bSpec.muR bSpec.lamR t = 0 := by ring
      unfold cs_c2 at hc2_0 ⊢
      linarith only [hc2_0, h0, hmul]
    have hPair := cs_gm_pairing_at_s iB hd0 hd1 hdLo hdHi hb hmono coord
      hSP_nn hSM_nn huP huM ht ht hc1_s hc1_s hc2_s hc2_s
    have hB_eq : cs_B bSpec t t s = cs_A bSpec t t s := by
      unfold cs_A cs_B; rw [mul_comm]
    have hC0_eq : cs_C0 bSpec t t = cs_c0 bSpec.muR bSpec.lamR t := by
      unfold cs_C0; exact Real.sqrt_mul_self hc0_nn
    have hPhi_eq : cs_A bSpec t t s * S_iso (c + x / 2) +
        cs_B bSpec t t s * S_iso (c - x / 2) + cs_C0 bSpec t t * x =
        Phi_sym_real bSpec t s c x := by
      rw [hB_eq, hC0_eq]
      unfold Phi_sym_real cs_A
      ring
    exact lt_of_lt_of_le hPhi (by dsimp only at hPair; rwa [← hPhi_eq])
  by_cases hc_col : c < 1 / 512
  · obtain ⟨t, ht, hc1_hi, hc2_0, hPhi⟩ :=
      check1_half_collar_band iB hs_pos.le hs_le_sHi hc_pos hc_col.le hxPos hx_le_2c
    exact hSymBridge t ht hc1_hi hc2_0 hPhi
  · have hc_ge : 1 / 512 ≤ c := le_of_not_gt hc_col
    by_cases hx_sm : x < S_iso c / 500
    · obtain ⟨t, ht, hc1_hi, hc2_0, hPhi⟩ :=
        check1_small_x_band iB hs_pos.le hs_le_sHi hc_ge hc_hi hxPos hx_sm.le
      exact hSymBridge t ht hc1_hi hc2_0 hPhi
    · have hx_ge : S_iso c / 500 ≤ x := le_of_not_gt hx_sm
      obtain ⟨t1, ht1, t2, ht2, hc1_1, hc1_2, hc2_1, hc2_2, hLo, hHi⟩ :=
        check4_band_pos iB hc_ge hc_hi hx_ge hxCap'
      have hPair := cs_gm_pairing_bound iB hd0 hd1 hdLo hdHi hb hmono coord
        hSP_nn hSM_nn huP huM ht1 ht2 hc1_1 hc1_2 hc2_1 hc2_2
      exact lt_of_lt_of_le (lt_min hLo hHi) hPair

end YuHalf.Duality


theorem solution :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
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
                 z_gm d (QStab.Sec9.secPlus coord f))), S_iso ((1 + QStab.E f) / 2) < Real.sqrt (y_gm d f * z_gm d f)) := @YuHalf.Duality.inductive_step_pos
