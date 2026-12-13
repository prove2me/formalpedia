-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P08_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:12:31.417779+00:00
-- url     : https://prove2.me/submissions/55c2bb9d-0118-4868-8231-fb53b1e6529b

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_134_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14305493 14305493) (.lf 16762207 16762207)) (.spT (.lf 14289519 14289519) (.lf 16746251 16746251))) (.spC (.spT (.lf 19218920 19218920) (.lf 20371745 20523875)) (.spT (.lf 19202982 19202982) (.lf 20351861 20503991)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14273602 14273602) (.lf 16730355 16730355)) (.spT (.lf 14257741 14257741) (.lf 16714518 16714518))) (.spC (.spT (.lf 19187108 19187108) (.lf 20341933 20494026)) (.spT (.lf 19171295 19171295) (.lf 20322077 20474171)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25352749 25352749) (.lf 30266194 30266194)) (.spT (.lf 25321105 25321105) (.lf 30234635 30234635))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14241937 14241937) (.lf 16698741 16698741)) (.spT (.lf 14226188 14226188) (.lf 16683023 16683023))) (.spC (.spT (.lf 19155545 19155545) (.lf 20302241 20454444)) (.spT (.lf 19139857 19139857) (.lf 20292333 20444536)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14210496 14210496) (.lf 16667363 16667363)) (.spT (.lf 14194858 14194858) (.lf 16651762 16651762))) (.spC (.spT (.lf 19124231 19124231) (.lf 20272516 20424683)) (.spT (.lf 19108666 19108666) (.lf 20262622 20414789)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25289741 25289741) (.lf 30203379 30203379)) (.spT (.lf 25258654 25258654) (.lf 30172424 30172424))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14179276 14179276) (.lf 16636219 16636219)) (.spT (.lf 14163749 14163749) (.lf 16620733 16620733))) (.spC (.spT (.lf 19093161 19093161) (.lf 20242815 20395064)) (.spT (.lf 19077718 19077718) (.lf 20232941 20385190)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14148276 14148276) (.lf 16605305 16605305)) (.spT (.lf 14132857 14132857) (.lf 16589934 16589934))) (.spC (.spT (.lf 19062334 19062334) (.lf 20213148 20365361)) (.spT (.lf 19047011 19047011) (.lf 20203288 20355501)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25227840 25227840) (.lf 30141766 30141766)) (.spT (.lf 25197297 25197297) (.lf 30111403 30111403))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14117492 14117492) (.lf 16574620 16574620)) (.spT (.lf 14102182 14102182) (.lf 16559363 16559363))) (.spC (.spT (.lf 19031748 19031748) (.lf 20187678 20335766)) (.spT (.lf 19016544 19016544) (.lf 20167963 20316052)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14086924 14086924) (.lf 16544162 16544162)) (.spT (.lf 14071720 14071720) (.lf 16529017 16529017))) (.spC (.spT (.lf 19001399 19001399) (.lf 20158149 20306209)) (.spT (.lf 18986313 18986313) (.lf 20138463 20286523)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_134_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25167024 25167024) (.lf 30081332 30081332)) (.spT (.lf 25137016 25137016) (.lf 30051549 30051549))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_134 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14305493 14305493) (.lf 16762207 16762207)) (.spT (.lf 14289519 14289519) (.lf 16746251 16746251))) (.spC (.spT (.lf 19218920 19218920) (.lf 20371745 20523875)) (.spT (.lf 19202982 19202982) (.lf 20351861 20503991)))) (.spT (.spC (.spT (.lf 14273602 14273602) (.lf 16730355 16730355)) (.spT (.lf 14257741 14257741) (.lf 16714518 16714518))) (.spC (.spT (.lf 19187108 19187108) (.lf 20341933 20494026)) (.spT (.lf 19171295 19171295) (.lf 20322077 20474171))))) (.spC (.spT (.lf 25352749 25352749) (.lf 30266194 30266194)) (.spT (.lf 25321105 25321105) (.lf 30234635 30234635)))) (.spT (.spC (.spT (.spC (.spT (.lf 14241937 14241937) (.lf 16698741 16698741)) (.spT (.lf 14226188 14226188) (.lf 16683023 16683023))) (.spC (.spT (.lf 19155545 19155545) (.lf 20302241 20454444)) (.spT (.lf 19139857 19139857) (.lf 20292333 20444536)))) (.spT (.spC (.spT (.lf 14210496 14210496) (.lf 16667363 16667363)) (.spT (.lf 14194858 14194858) (.lf 16651762 16651762))) (.spC (.spT (.lf 19124231 19124231) (.lf 20272516 20424683)) (.spT (.lf 19108666 19108666) (.lf 20262622 20414789))))) (.spC (.spT (.lf 25289741 25289741) (.lf 30203379 30203379)) (.spT (.lf 25258654 25258654) (.lf 30172424 30172424))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14179276 14179276) (.lf 16636219 16636219)) (.spT (.lf 14163749 14163749) (.lf 16620733 16620733))) (.spC (.spT (.lf 19093161 19093161) (.lf 20242815 20395064)) (.spT (.lf 19077718 19077718) (.lf 20232941 20385190)))) (.spT (.spC (.spT (.lf 14148276 14148276) (.lf 16605305 16605305)) (.spT (.lf 14132857 14132857) (.lf 16589934 16589934))) (.spC (.spT (.lf 19062334 19062334) (.lf 20213148 20365361)) (.spT (.lf 19047011 19047011) (.lf 20203288 20355501))))) (.spC (.spT (.lf 25227840 25227840) (.lf 30141766 30141766)) (.spT (.lf 25197297 25197297) (.lf 30111403 30111403)))) (.spT (.spC (.spT (.spC (.spT (.lf 14117492 14117492) (.lf 16574620 16574620)) (.spT (.lf 14102182 14102182) (.lf 16559363 16559363))) (.spC (.spT (.lf 19031748 19031748) (.lf 20187678 20335766)) (.spT (.lf 19016544 19016544) (.lf 20167963 20316052)))) (.spT (.spC (.spT (.lf 14086924 14086924) (.lf 16544162 16544162)) (.spT (.lf 14071720 14071720) (.lf 16529017 16529017))) (.spC (.spT (.lf 19001399 19001399) (.lf 20158149 20306209)) (.spT (.lf 18986313 18986313) (.lf 20138463 20286523))))) (.spC (.spT (.lf 25167024 25167024) (.lf 30081332 30081332)) (.spT (.lf 25137016 25137016) (.lf 30051549 30051549)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩) (by decide +kernel) c4_B0a_sub_134_p0 c4_B0a_sub_134_p1) c4_B0a_sub_134_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩) (by decide +kernel) c4_B0a_sub_134_p3 c4_B0a_sub_134_p4) c4_B0a_sub_134_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩) (by decide +kernel) c4_B0a_sub_134_p6 c4_B0a_sub_134_p7) c4_B0a_sub_134_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩) (by decide +kernel) c4_B0a_sub_134_p9 c4_B0a_sub_134_p10) c4_B0a_sub_134_p11)))

private theorem c4_B0a_sub_135_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14056569 14056569) (.lf 16513927 16513927)) (.spT (.lf 14041470 14041470) (.lf 16498894 16498894))) (.spC (.spT (.lf 18971286 18971286) (.lf 20120474 20276079)) (.spT (.lf 18956317 18956317) (.lf 20110649 20266254)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14026424 14026424) (.lf 16483915 16483915)) (.spT (.lf 14011430 14011430) (.lf 16468992 16468992))) (.spC (.spT (.lf 18941406 18941406) (.lf 20091029 20246594)) (.spT (.lf 18926553 18926553) (.lf 20081219 20236784)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25107271 25107271) (.lf 30022052 30022052)) (.spT (.lf 25077787 25077787) (.lf 29992838 29992838))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13996488 13996488) (.lf 16454123 16454123)) (.spT (.lf 13981598 13981598) (.lf 16439308 16439308))) (.spC (.spT (.lf 18911757 18911757) (.lf 20061608 20217249)) (.spT (.lf 18897018 18897018) (.lf 20051818 20207458)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13966759 13966759) (.lf 16424548 16424548)) (.spT (.lf 13951971 13951971) (.lf 16409841 16409841))) (.spC (.spT (.lf 18882337 18882337) (.lf 20032236 20186651)) (.spT (.lf 18867712 18867712) (.lf 20022454 20176869)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25048561 25048561) (.lf 29963905 29963905)) (.spT (.lf 25019591 25019591) (.lf 29935249 29935249))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13937234 13937234) (.lf 16395188 16395188)) (.spT (.lf 13922548 13922548) (.lf 16380589 16380589))) (.spC (.spT (.lf 18853143 18853143) (.lf 19999379 20155084)) (.spT (.lf 18838630 18838630) (.lf 19989614 20145319)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13907912 13907912) (.lf 16366042 16366042)) (.spT (.lf 13893326 13893326) (.lf 16351549 16351549))) (.spC (.spT (.lf 18824173 18824173) (.lf 19970126 20125792)) (.spT (.lf 18809772 18809772) (.lf 19960375 20116041)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24990874 24990874) (.lf 29906869 29906869)) (.spT (.lf 24962407 24962407) (.lf 29878760 29878760))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13878790 13878790) (.lf 16337108 16337108)) (.spT (.lf 13864304 13864304) (.lf 16322719 16322719))) (.spC (.spT (.lf 18795426 18795426) (.lf 19950633 20106387)) (.spT (.lf 18781135 18781135) (.lf 19931160 20086914)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13849867 13849867) (.lf 16308383 16308383)) (.spT (.lf 13835479 13835479) (.lf 16294098 16294098))) (.spC (.spT (.lf 18766898 18766898) (.lf 19919042 20073544)) (.spT (.lf 18752716 18752716) (.lf 19899589 20054092)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_135_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24934189 24934189) (.lf 29850922 29850922)) (.spT (.lf 24906217 24906217) (.lf 29823351 29823351))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_135 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14056569 14056569) (.lf 16513927 16513927)) (.spT (.lf 14041470 14041470) (.lf 16498894 16498894))) (.spC (.spT (.lf 18971286 18971286) (.lf 20120474 20276079)) (.spT (.lf 18956317 18956317) (.lf 20110649 20266254)))) (.spT (.spC (.spT (.lf 14026424 14026424) (.lf 16483915 16483915)) (.spT (.lf 14011430 14011430) (.lf 16468992 16468992))) (.spC (.spT (.lf 18941406 18941406) (.lf 20091029 20246594)) (.spT (.lf 18926553 18926553) (.lf 20081219 20236784))))) (.spC (.spT (.lf 25107271 25107271) (.lf 30022052 30022052)) (.spT (.lf 25077787 25077787) (.lf 29992838 29992838)))) (.spT (.spC (.spT (.spC (.spT (.lf 13996488 13996488) (.lf 16454123 16454123)) (.spT (.lf 13981598 13981598) (.lf 16439308 16439308))) (.spC (.spT (.lf 18911757 18911757) (.lf 20061608 20217249)) (.spT (.lf 18897018 18897018) (.lf 20051818 20207458)))) (.spT (.spC (.spT (.lf 13966759 13966759) (.lf 16424548 16424548)) (.spT (.lf 13951971 13951971) (.lf 16409841 16409841))) (.spC (.spT (.lf 18882337 18882337) (.lf 20032236 20186651)) (.spT (.lf 18867712 18867712) (.lf 20022454 20176869))))) (.spC (.spT (.lf 25048561 25048561) (.lf 29963905 29963905)) (.spT (.lf 25019591 25019591) (.lf 29935249 29935249))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13937234 13937234) (.lf 16395188 16395188)) (.spT (.lf 13922548 13922548) (.lf 16380589 16380589))) (.spC (.spT (.lf 18853143 18853143) (.lf 19999379 20155084)) (.spT (.lf 18838630 18838630) (.lf 19989614 20145319)))) (.spT (.spC (.spT (.lf 13907912 13907912) (.lf 16366042 16366042)) (.spT (.lf 13893326 13893326) (.lf 16351549 16351549))) (.spC (.spT (.lf 18824173 18824173) (.lf 19970126 20125792)) (.spT (.lf 18809772 18809772) (.lf 19960375 20116041))))) (.spC (.spT (.lf 24990874 24990874) (.lf 29906869 29906869)) (.spT (.lf 24962407 24962407) (.lf 29878760 29878760)))) (.spT (.spC (.spT (.spC (.spT (.lf 13878790 13878790) (.lf 16337108 16337108)) (.spT (.lf 13864304 13864304) (.lf 16322719 16322719))) (.spC (.spT (.lf 18795426 18795426) (.lf 19950633 20106387)) (.spT (.lf 18781135 18781135) (.lf 19931160 20086914)))) (.spT (.spC (.spT (.lf 13849867 13849867) (.lf 16308383 16308383)) (.spT (.lf 13835479 13835479) (.lf 16294098 16294098))) (.spC (.spT (.lf 18766898 18766898) (.lf 19919042 20073544)) (.spT (.lf 18752716 18752716) (.lf 19899589 20054092))))) (.spC (.spT (.lf 24934189 24934189) (.lf 29850922 29850922)) (.spT (.lf 24906217 24906217) (.lf 29823351 29823351)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩) (by decide +kernel) c4_B0a_sub_135_p0 c4_B0a_sub_135_p1) c4_B0a_sub_135_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩) (by decide +kernel) c4_B0a_sub_135_p3 c4_B0a_sub_135_p4) c4_B0a_sub_135_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩) (by decide +kernel) c4_B0a_sub_135_p6 c4_B0a_sub_135_p7) c4_B0a_sub_135_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩) (by decide +kernel) c4_B0a_sub_135_p9 c4_B0a_sub_135_p10) c4_B0a_sub_135_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14305493 14305493) (.lf 16762207 16762207)) (.spT (.lf 14289519 14289519) (.lf 16746251 16746251))) (.spC (.spT (.lf 19218920 19218920) (.lf 20371745 20523875)) (.spT (.lf 19202982 19202982) (.lf 20351861 20503991)))) (.spT (.spC (.spT (.lf 14273602 14273602) (.lf 16730355 16730355)) (.spT (.lf 14257741 14257741) (.lf 16714518 16714518))) (.spC (.spT (.lf 19187108 19187108) (.lf 20341933 20494026)) (.spT (.lf 19171295 19171295) (.lf 20322077 20474171))))) (.spC (.spT (.lf 25352749 25352749) (.lf 30266194 30266194)) (.spT (.lf 25321105 25321105) (.lf 30234635 30234635)))) (.spT (.spC (.spT (.spC (.spT (.lf 14241937 14241937) (.lf 16698741 16698741)) (.spT (.lf 14226188 14226188) (.lf 16683023 16683023))) (.spC (.spT (.lf 19155545 19155545) (.lf 20302241 20454444)) (.spT (.lf 19139857 19139857) (.lf 20292333 20444536)))) (.spT (.spC (.spT (.lf 14210496 14210496) (.lf 16667363 16667363)) (.spT (.lf 14194858 14194858) (.lf 16651762 16651762))) (.spC (.spT (.lf 19124231 19124231) (.lf 20272516 20424683)) (.spT (.lf 19108666 19108666) (.lf 20262622 20414789))))) (.spC (.spT (.lf 25289741 25289741) (.lf 30203379 30203379)) (.spT (.lf 25258654 25258654) (.lf 30172424 30172424))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14179276 14179276) (.lf 16636219 16636219)) (.spT (.lf 14163749 14163749) (.lf 16620733 16620733))) (.spC (.spT (.lf 19093161 19093161) (.lf 20242815 20395064)) (.spT (.lf 19077718 19077718) (.lf 20232941 20385190)))) (.spT (.spC (.spT (.lf 14148276 14148276) (.lf 16605305 16605305)) (.spT (.lf 14132857 14132857) (.lf 16589934 16589934))) (.spC (.spT (.lf 19062334 19062334) (.lf 20213148 20365361)) (.spT (.lf 19047011 19047011) (.lf 20203288 20355501))))) (.spC (.spT (.lf 25227840 25227840) (.lf 30141766 30141766)) (.spT (.lf 25197297 25197297) (.lf 30111403 30111403)))) (.spT (.spC (.spT (.spC (.spT (.lf 14117492 14117492) (.lf 16574620 16574620)) (.spT (.lf 14102182 14102182) (.lf 16559363 16559363))) (.spC (.spT (.lf 19031748 19031748) (.lf 20187678 20335766)) (.spT (.lf 19016544 19016544) (.lf 20167963 20316052)))) (.spT (.spC (.spT (.lf 14086924 14086924) (.lf 16544162 16544162)) (.spT (.lf 14071720 14071720) (.lf 16529017 16529017))) (.spC (.spT (.lf 19001399 19001399) (.lf 20158149 20306209)) (.spT (.lf 18986313 18986313) (.lf 20138463 20286523))))) (.spC (.spT (.lf 25167024 25167024) (.lf 30081332 30081332)) (.spT (.lf 25137016 25137016) (.lf 30051549 30051549)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14056569 14056569) (.lf 16513927 16513927)) (.spT (.lf 14041470 14041470) (.lf 16498894 16498894))) (.spC (.spT (.lf 18971286 18971286) (.lf 20120474 20276079)) (.spT (.lf 18956317 18956317) (.lf 20110649 20266254)))) (.spT (.spC (.spT (.lf 14026424 14026424) (.lf 16483915 16483915)) (.spT (.lf 14011430 14011430) (.lf 16468992 16468992))) (.spC (.spT (.lf 18941406 18941406) (.lf 20091029 20246594)) (.spT (.lf 18926553 18926553) (.lf 20081219 20236784))))) (.spC (.spT (.lf 25107271 25107271) (.lf 30022052 30022052)) (.spT (.lf 25077787 25077787) (.lf 29992838 29992838)))) (.spT (.spC (.spT (.spC (.spT (.lf 13996488 13996488) (.lf 16454123 16454123)) (.spT (.lf 13981598 13981598) (.lf 16439308 16439308))) (.spC (.spT (.lf 18911757 18911757) (.lf 20061608 20217249)) (.spT (.lf 18897018 18897018) (.lf 20051818 20207458)))) (.spT (.spC (.spT (.lf 13966759 13966759) (.lf 16424548 16424548)) (.spT (.lf 13951971 13951971) (.lf 16409841 16409841))) (.spC (.spT (.lf 18882337 18882337) (.lf 20032236 20186651)) (.spT (.lf 18867712 18867712) (.lf 20022454 20176869))))) (.spC (.spT (.lf 25048561 25048561) (.lf 29963905 29963905)) (.spT (.lf 25019591 25019591) (.lf 29935249 29935249))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13937234 13937234) (.lf 16395188 16395188)) (.spT (.lf 13922548 13922548) (.lf 16380589 16380589))) (.spC (.spT (.lf 18853143 18853143) (.lf 19999379 20155084)) (.spT (.lf 18838630 18838630) (.lf 19989614 20145319)))) (.spT (.spC (.spT (.lf 13907912 13907912) (.lf 16366042 16366042)) (.spT (.lf 13893326 13893326) (.lf 16351549 16351549))) (.spC (.spT (.lf 18824173 18824173) (.lf 19970126 20125792)) (.spT (.lf 18809772 18809772) (.lf 19960375 20116041))))) (.spC (.spT (.lf 24990874 24990874) (.lf 29906869 29906869)) (.spT (.lf 24962407 24962407) (.lf 29878760 29878760)))) (.spT (.spC (.spT (.spC (.spT (.lf 13878790 13878790) (.lf 16337108 16337108)) (.spT (.lf 13864304 13864304) (.lf 16322719 16322719))) (.spC (.spT (.lf 18795426 18795426) (.lf 19950633 20106387)) (.spT (.lf 18781135 18781135) (.lf 19931160 20086914)))) (.spT (.spC (.spT (.lf 13849867 13849867) (.lf 16308383 16308383)) (.spT (.lf 13835479 13835479) (.lf 16294098 16294098))) (.spC (.spT (.lf 18766898 18766898) (.lf 19919042 20073544)) (.spT (.lf 18752716 18752716) (.lf 19899589 20054092))))) (.spC (.spT (.lf 24934189 24934189) (.lf 29850922 29850922)) (.spT (.lf 24906217 24906217) (.lf 29823351 29823351)))))) = true) :=
  ⟨c4_B0a_sub_134, c4_B0a_sub_135⟩
