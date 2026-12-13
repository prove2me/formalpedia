-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:57.241721+00:00
-- url     : https://prove2.me/submissions/8e2fca4f-4aeb-4190-b92a-fa8d969ae600

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B12_sub_15_p0 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 25330982 62128350) (.lf 25330982 62128350)) (.spC (.lf 24841967 59976684) (.lf 24841967 59976684))) (.spC (.spC (.lf 24434564 58253023) (.lf 24434564 58253023)) (.spC (.lf 24173865 56878431) (.lf 24173865 56878431)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_15_p1 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 23945007 55729981) (.lf 23945007 55729981)) (.spC (.lf 23805522 54800078) (.lf 23805522 54800078))) (.spC (.spC (.lf 23666511 53990189) (.lf 23666511 53990189)) (.spC (.lf 23597244 53320600) (.lf 23597244 53320600)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_15 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 25330982 62128350) (.lf 25330982 62128350)) (.spC (.lf 24841967 59976684) (.lf 24841967 59976684))) (.spC (.spC (.lf 24434564 58253023) (.lf 24434564 58253023)) (.spC (.lf 24173865 56878431) (.lf 24173865 56878431)))) (.spC (.spC (.spC (.lf 23945007 55729981) (.lf 23945007 55729981)) (.spC (.lf 23805522 54800078) (.lf 23805522 54800078))) (.spC (.spC (.lf 23666511 53990189) (.lf 23666511 53990189)) (.spC (.lf 23597244 53320600) (.lf 23597244 53320600))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B12_sub_15_p0 c4_B12_sub_15_p1)

private theorem c4_B12_sub_16_p0 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 41877946 102980132) (.lf 41877946 102980132)) (.spC (.lf 41633522 100902529) (.lf 41633522 100902529))) (.spC (.spC (.lf 41512024 99240939) (.lf 41512024 99240939)) (.spC (.lf 41471524 97944953) (.lf 41471524 97944953)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_16_p1 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 41471208 96918692) (.lf 41471208 96918692)) (.spC (.lf 41552365 96107123) (.lf 41552365 96107123))) (.spC (.lf 41796313 95130539) (.lf 41796313 95130539))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_16 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 41877946 102980132) (.lf 41877946 102980132)) (.spC (.lf 41633522 100902529) (.lf 41633522 100902529))) (.spC (.spC (.lf 41512024 99240939) (.lf 41512024 99240939)) (.spC (.lf 41471524 97944953) (.lf 41471524 97944953)))) (.spC (.spC (.spC (.lf 41471208 96918692) (.lf 41471208 96918692)) (.spC (.lf 41552365 96107123) (.lf 41552365 96107123))) (.spC (.lf 41796313 95130539) (.lf 41796313 95130539)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B12_sub_16_p0 c4_B12_sub_16_p1)

theorem c4_B12_sub_17 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 75029214 184130367) (.lf 75029214 184130367)) (.spC (.lf 75617678 181040929) (.lf 75617678 181040929))) (.spC (.spC (.lf 76804419 179469171) (.lf 76804419 179469171)) (.spC (.lf 77937228 178487403) (.lf 77937228 178487403)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_18 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 140937248 350366996) (.lf 140937248 350366996)) (.spC (.lf 143717075 347865152) (.lf 143717075 347865152))) (.spC (.spC (.lf 146833029 346992441) (.lf 146833029 346992441)) (.lf 148281087 346992441))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_19 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 274294413 688017872) (.lf 274294413 688017872)) (.spC (.lf 287460545 688566461) (.lf 287460545 688566461))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_20 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 446616165 1148896815) (.lf 529322862 1384610903)) (.lf 543112837 1385671670)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_21 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 867705323 2322439643) (.lf 1028391494 2788429539)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_23_p0 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12672666 28466918) (.lf 15748556 35356911)) (.spT (.lf 12598557 28200221) (.lf 15656459 35049922))) (.spC (.spT (.lf 12525118 27814234) (.lf 15565195 34745610)) (.spT (.lf 12319055 27573748) (.lf 15459207 34457926)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p1 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12247073 27282947) (.lf 15368876 34186934)) (.spT (.lf 12187448 26972485) (.lf 15294052 33902603))) (.spC (.spT (.lf 12104389 26766882) (.lf 15189821 33649770)) (.spT (.lf 11927365 26430861) (.lf 15115869 33398332)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p2 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11975269 26221974) (.lf 15027789 33148845)) (.spT (.lf 11788520 26013483) (.lf 14939907 32899847))) (.spC (.spT (.lf 11742560 25705729) (.lf 14881660 32681507)) (.spT (.lf 11674024 25514823) (.lf 14794803 32449886)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p3 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11617238 25332234) (.lf 14722836 32233564)) (.spT (.lf 11457416 25029503) (.lf 14665493 32018527))) (.spC (.spT (.lf 11401592 24849412) (.lf 14594037 31804383)) (.spT (.lf 11346028 24684167) (.lf 14522916 31605244)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p4 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11297463 24410657) (.lf 14460752 31415084)) (.spT (.lf 11140884 24240645) (.lf 14404375 31217764))) (.spC (.spT (.lf 11198555 24078080) (.lf 14334150 31021184)) (.spT (.lf 11154896 23923527) (.lf 14278267 30839562)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p5 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11010790 23664990) (.lf 14236173 30671856)) (.spT (.lf 10957131 23518756) (.lf 14166796 30491476))) (.spC (.spT (.lf 10804372 23270455) (.lf 14111833 30326372)) (.spT (.lf 10762209 23119011) (.lf 14056762 30147392)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p6 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10720846 22996263) (.lf 14002738 29997631)) (.spT (.lf 10689468 22798282) (.lf 13961754 29833697))) (.spC (.spT (.lf 10647793 22621697) (.lf 13907322 29684008)) (.spT (.lf 10616659 22493243) (.lf 13866657 29534905)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_23_p7 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10477428 22364836) (.lf 13825885 29385793)) (.spT (.lf 10436581 22243978) (.lf 13771983 29237563))) (.spC (.spT (.lf 10406124 22023008) (.lf 13731792 29103463)) (.spT (.lf 10375667 21896365) (.lf 13691601 28956097)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_23 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12672666 28466918) (.lf 15748556 35356911)) (.spT (.lf 12598557 28200221) (.lf 15656459 35049922))) (.spC (.spT (.lf 12525118 27814234) (.lf 15565195 34745610)) (.spT (.lf 12319055 27573748) (.lf 15459207 34457926)))) (.spC (.spC (.spT (.lf 12247073 27282947) (.lf 15368876 34186934)) (.spT (.lf 12187448 26972485) (.lf 15294052 33902603))) (.spC (.spT (.lf 12104389 26766882) (.lf 15189821 33649770)) (.spT (.lf 11927365 26430861) (.lf 15115869 33398332))))) (.spC (.spC (.spC (.spT (.lf 11975269 26221974) (.lf 15027789 33148845)) (.spT (.lf 11788520 26013483) (.lf 14939907 32899847))) (.spC (.spT (.lf 11742560 25705729) (.lf 14881660 32681507)) (.spT (.lf 11674024 25514823) (.lf 14794803 32449886)))) (.spC (.spC (.spT (.lf 11617238 25332234) (.lf 14722836 32233564)) (.spT (.lf 11457416 25029503) (.lf 14665493 32018527))) (.spC (.spT (.lf 11401592 24849412) (.lf 14594037 31804383)) (.spT (.lf 11346028 24684167) (.lf 14522916 31605244)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11297463 24410657) (.lf 14460752 31415084)) (.spT (.lf 11140884 24240645) (.lf 14404375 31217764))) (.spC (.spT (.lf 11198555 24078080) (.lf 14334150 31021184)) (.spT (.lf 11154896 23923527) (.lf 14278267 30839562)))) (.spC (.spC (.spT (.lf 11010790 23664990) (.lf 14236173 30671856)) (.spT (.lf 10957131 23518756) (.lf 14166796 30491476))) (.spC (.spT (.lf 10804372 23270455) (.lf 14111833 30326372)) (.spT (.lf 10762209 23119011) (.lf 14056762 30147392))))) (.spC (.spC (.spC (.spT (.lf 10720846 22996263) (.lf 14002738 29997631)) (.spT (.lf 10689468 22798282) (.lf 13961754 29833697))) (.spC (.spT (.lf 10647793 22621697) (.lf 13907322 29684008)) (.spT (.lf 10616659 22493243) (.lf 13866657 29534905)))) (.spC (.spC (.spT (.lf 10477428 22364836) (.lf 13825885 29385793)) (.spT (.lf 10436581 22243978) (.lf 13771983 29237563))) (.spC (.spT (.lf 10406124 22023008) (.lf 13731792 29103463)) (.spT (.lf 10375667 21896365) (.lf 13691601 28956097))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B12_sub_23_p0 c4_B12_sub_23_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B12_sub_23_p2 c4_B12_sub_23_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B12_sub_23_p4 c4_B12_sub_23_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B12_sub_23_p6 c4_B12_sub_23_p7)))

private theorem c4_B12_sub_24_p0 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10336266 21799351) (.lf 13639608 28832274)) (.spT (.lf 10305983 21686756) (.lf 13599648 28699074))) (.spC (.spT (.lf 10170000 21468711) (.lf 13559999 28566523)) (.spT (.lf 10140205 21357083) (.lf 13520273 28434101)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p1 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 10110525 21258821) (.lf 10110525 21258821)) (.lf 13480700 28315125)) (.spT (.spC (.lf 10080933 21147955) (.lf 10080933 21147955)) (.lf 13441244 28183606))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p2 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 10061206 20964881) (.spT (.lf 8303458 17444741) (.lf 10026817 20969794))) (.lf 13414941 28091569)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p3 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8283235 17387486) (.lf 10002397 20903953)) (.spT (.lf 8267009 17335594) (.lf 9982803 20845173))) (.lf 13375716 27960819)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p4 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8251172 17247040) (.lf 9963679 20788817)) (.spT (.lf 8234993 17166299) (.lf 9944142 20739975))) (.lf 13337003 27844795)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p5 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8213206 17105022) (.lf 9917833 20669243)) (.spT (.lf 8197227 17054070) (.lf 9898538 20611357))) (.lf 13310980 27740701)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p6 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8181193 17003451) (.lf 9879177 20553780)) (.spT (.lf 8165261 16957458) (.lf 9859938 20500873))) (.lf 13272008 27623773)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p7 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8130109 16891188) (.lf 9840699 20446910)) (.spT (.lf 8095062 16821340) (.lf 9821497 20389306))) (.lf 13246111 27520187)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p8 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8072252 16768591) (.lf 9793822 20326503)) (.spT (.lf 8064445 16724673) (.lf 9784350 20279144))) (.lf 13207291 27416635)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p9 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8040918 16674248) (.lf 9755805 20218350)) (.spT (.lf 8033126 16630416) (.lf 9746352 20171083))) (.lf 13181520 27313554)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p10 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8021344 16578607) (.lf 9732057 20114081)) (.spT (.lf 7967856 16500365) (.lf 9713196 20066929))) (.lf 13149433 27210874)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_24_p11 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7952302 16453247) (.lf 9694235 20012849)) (.spT (.lf 7933000 16414828) (.lf 9670705 19965790))) (.lf 13123763 27114612)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_24 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10336266 21799351) (.lf 13639608 28832274)) (.spT (.lf 10305983 21686756) (.lf 13599648 28699074))) (.spC (.spT (.lf 10170000 21468711) (.lf 13559999 28566523)) (.spT (.lf 10140205 21357083) (.lf 13520273 28434101)))) (.spC (.spC (.spT (.spC (.lf 10110525 21258821) (.lf 10110525 21258821)) (.lf 13480700 28315125)) (.spT (.spC (.lf 10080933 21147955) (.lf 10080933 21147955)) (.lf 13441244 28183606))) (.spC (.spT (.spC (.lf 10061206 20964881) (.spT (.lf 8303458 17444741) (.lf 10026817 20969794))) (.lf 13414941 28091569)) (.spT (.spC (.spT (.lf 8283235 17387486) (.lf 10002397 20903953)) (.spT (.lf 8267009 17335594) (.lf 9982803 20845173))) (.lf 13375716 27960819))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8251172 17247040) (.lf 9963679 20788817)) (.spT (.lf 8234993 17166299) (.lf 9944142 20739975))) (.lf 13337003 27844795)) (.spT (.spC (.spT (.lf 8213206 17105022) (.lf 9917833 20669243)) (.spT (.lf 8197227 17054070) (.lf 9898538 20611357))) (.lf 13310980 27740701))) (.spC (.spT (.spC (.spT (.lf 8181193 17003451) (.lf 9879177 20553780)) (.spT (.lf 8165261 16957458) (.lf 9859938 20500873))) (.lf 13272008 27623773)) (.spT (.spC (.spT (.lf 8130109 16891188) (.lf 9840699 20446910)) (.spT (.lf 8095062 16821340) (.lf 9821497 20389306))) (.lf 13246111 27520187)))) (.spC (.spC (.spT (.spC (.spT (.lf 8072252 16768591) (.lf 9793822 20326503)) (.spT (.lf 8064445 16724673) (.lf 9784350 20279144))) (.lf 13207291 27416635)) (.spT (.spC (.spT (.lf 8040918 16674248) (.lf 9755805 20218350)) (.spT (.lf 8033126 16630416) (.lf 9746352 20171083))) (.lf 13181520 27313554))) (.spC (.spT (.spC (.spT (.lf 8021344 16578607) (.lf 9732057 20114081)) (.spT (.lf 7967856 16500365) (.lf 9713196 20066929))) (.lf 13149433 27210874)) (.spT (.spC (.spT (.lf 7952302 16453247) (.lf 9694235 20012849)) (.spT (.lf 7933000 16414828) (.lf 9670705 19965790))) (.lf 13123763 27114612)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p2 c4_B12_sub_24_p3))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p4 c4_B12_sub_24_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p6 c4_B12_sub_24_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p8 c4_B12_sub_24_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B12_sub_24_p10 c4_B12_sub_24_p11))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 25330982 62128350) (.lf 25330982 62128350)) (.spC (.lf 24841967 59976684) (.lf 24841967 59976684))) (.spC (.spC (.lf 24434564 58253023) (.lf 24434564 58253023)) (.spC (.lf 24173865 56878431) (.lf 24173865 56878431)))) (.spC (.spC (.spC (.lf 23945007 55729981) (.lf 23945007 55729981)) (.spC (.lf 23805522 54800078) (.lf 23805522 54800078))) (.spC (.spC (.lf 23666511 53990189) (.lf 23666511 53990189)) (.spC (.lf 23597244 53320600) (.lf 23597244 53320600))))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 41877946 102980132) (.lf 41877946 102980132)) (.spC (.lf 41633522 100902529) (.lf 41633522 100902529))) (.spC (.spC (.lf 41512024 99240939) (.lf 41512024 99240939)) (.spC (.lf 41471524 97944953) (.lf 41471524 97944953)))) (.spC (.spC (.spC (.lf 41471208 96918692) (.lf 41471208 96918692)) (.spC (.lf 41552365 96107123) (.lf 41552365 96107123))) (.spC (.lf 41796313 95130539) (.lf 41796313 95130539)))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 75029214 184130367) (.lf 75029214 184130367)) (.spC (.lf 75617678 181040929) (.lf 75617678 181040929))) (.spC (.spC (.lf 76804419 179469171) (.lf 76804419 179469171)) (.spC (.lf 77937228 178487403) (.lf 77937228 178487403)))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 140937248 350366996) (.lf 140937248 350366996)) (.spC (.lf 143717075 347865152) (.lf 143717075 347865152))) (.spC (.spC (.lf 146833029 346992441) (.lf 146833029 346992441)) (.lf 148281087 346992441))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 274294413 688017872) (.lf 274294413 688017872)) (.spC (.lf 287460545 688566461) (.lf 287460545 688566461))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 446616165 1148896815) (.lf 529322862 1384610903)) (.lf 543112837 1385671670)) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 867705323 2322439643) (.lf 1028391494 2788429539)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12672666 28466918) (.lf 15748556 35356911)) (.spT (.lf 12598557 28200221) (.lf 15656459 35049922))) (.spC (.spT (.lf 12525118 27814234) (.lf 15565195 34745610)) (.spT (.lf 12319055 27573748) (.lf 15459207 34457926)))) (.spC (.spC (.spT (.lf 12247073 27282947) (.lf 15368876 34186934)) (.spT (.lf 12187448 26972485) (.lf 15294052 33902603))) (.spC (.spT (.lf 12104389 26766882) (.lf 15189821 33649770)) (.spT (.lf 11927365 26430861) (.lf 15115869 33398332))))) (.spC (.spC (.spC (.spT (.lf 11975269 26221974) (.lf 15027789 33148845)) (.spT (.lf 11788520 26013483) (.lf 14939907 32899847))) (.spC (.spT (.lf 11742560 25705729) (.lf 14881660 32681507)) (.spT (.lf 11674024 25514823) (.lf 14794803 32449886)))) (.spC (.spC (.spT (.lf 11617238 25332234) (.lf 14722836 32233564)) (.spT (.lf 11457416 25029503) (.lf 14665493 32018527))) (.spC (.spT (.lf 11401592 24849412) (.lf 14594037 31804383)) (.spT (.lf 11346028 24684167) (.lf 14522916 31605244)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11297463 24410657) (.lf 14460752 31415084)) (.spT (.lf 11140884 24240645) (.lf 14404375 31217764))) (.spC (.spT (.lf 11198555 24078080) (.lf 14334150 31021184)) (.spT (.lf 11154896 23923527) (.lf 14278267 30839562)))) (.spC (.spC (.spT (.lf 11010790 23664990) (.lf 14236173 30671856)) (.spT (.lf 10957131 23518756) (.lf 14166796 30491476))) (.spC (.spT (.lf 10804372 23270455) (.lf 14111833 30326372)) (.spT (.lf 10762209 23119011) (.lf 14056762 30147392))))) (.spC (.spC (.spC (.spT (.lf 10720846 22996263) (.lf 14002738 29997631)) (.spT (.lf 10689468 22798282) (.lf 13961754 29833697))) (.spC (.spT (.lf 10647793 22621697) (.lf 13907322 29684008)) (.spT (.lf 10616659 22493243) (.lf 13866657 29534905)))) (.spC (.spC (.spT (.lf 10477428 22364836) (.lf 13825885 29385793)) (.spT (.lf 10436581 22243978) (.lf 13771983 29237563))) (.spC (.spT (.lf 10406124 22023008) (.lf 13731792 29103463)) (.spT (.lf 10375667 21896365) (.lf 13691601 28956097))))))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10336266 21799351) (.lf 13639608 28832274)) (.spT (.lf 10305983 21686756) (.lf 13599648 28699074))) (.spC (.spT (.lf 10170000 21468711) (.lf 13559999 28566523)) (.spT (.lf 10140205 21357083) (.lf 13520273 28434101)))) (.spC (.spC (.spT (.spC (.lf 10110525 21258821) (.lf 10110525 21258821)) (.lf 13480700 28315125)) (.spT (.spC (.lf 10080933 21147955) (.lf 10080933 21147955)) (.lf 13441244 28183606))) (.spC (.spT (.spC (.lf 10061206 20964881) (.spT (.lf 8303458 17444741) (.lf 10026817 20969794))) (.lf 13414941 28091569)) (.spT (.spC (.spT (.lf 8283235 17387486) (.lf 10002397 20903953)) (.spT (.lf 8267009 17335594) (.lf 9982803 20845173))) (.lf 13375716 27960819))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8251172 17247040) (.lf 9963679 20788817)) (.spT (.lf 8234993 17166299) (.lf 9944142 20739975))) (.lf 13337003 27844795)) (.spT (.spC (.spT (.lf 8213206 17105022) (.lf 9917833 20669243)) (.spT (.lf 8197227 17054070) (.lf 9898538 20611357))) (.lf 13310980 27740701))) (.spC (.spT (.spC (.spT (.lf 8181193 17003451) (.lf 9879177 20553780)) (.spT (.lf 8165261 16957458) (.lf 9859938 20500873))) (.lf 13272008 27623773)) (.spT (.spC (.spT (.lf 8130109 16891188) (.lf 9840699 20446910)) (.spT (.lf 8095062 16821340) (.lf 9821497 20389306))) (.lf 13246111 27520187)))) (.spC (.spC (.spT (.spC (.spT (.lf 8072252 16768591) (.lf 9793822 20326503)) (.spT (.lf 8064445 16724673) (.lf 9784350 20279144))) (.lf 13207291 27416635)) (.spT (.spC (.spT (.lf 8040918 16674248) (.lf 9755805 20218350)) (.spT (.lf 8033126 16630416) (.lf 9746352 20171083))) (.lf 13181520 27313554))) (.spC (.spT (.spC (.spT (.lf 8021344 16578607) (.lf 9732057 20114081)) (.spT (.lf 7967856 16500365) (.lf 9713196 20066929))) (.lf 13149433 27210874)) (.spT (.spC (.spT (.lf 7952302 16453247) (.lf 9694235 20012849)) (.spT (.lf 7933000 16414828) (.lf 9670705 19965790))) (.lf 13123763 27114612)))))) = true) :=
  ⟨c4_B12_sub_15, c4_B12_sub_16, c4_B12_sub_17, c4_B12_sub_18, c4_B12_sub_19, c4_B12_sub_20, c4_B12_sub_21, c4_B12_bot_s0_3, c4_B12_sub_23, c4_B12_sub_24⟩
