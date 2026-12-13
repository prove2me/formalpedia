-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:40.269054+00:00
-- url     : https://prove2.me/submissions/fcb65920-84a1-4019-b6b4-fc901fef2fc3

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_120_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57513326 57513326) (.lf 60772375 64028797)) (.spT (.lf 57480218 57480218) (.lf 60772375 64028797))) (.lf 82684789 82684789)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57448328 57448328) (.lf 60742715 63965023)) (.spT (.lf 57417634 57417634) (.lf 60742715 63965023))) (.lf 82640241 82640241)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57388117 57388117) (.lf 60713056 63901249)) (.spT (.lf 57359758 57359758) (.lf 60653939 63871690))) (.lf 82601769 82601769)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57332539 57332539) (.lf 60653939 63837295)) (.spT (.lf 57306441 57306441) (.lf 60624380 63807737))) (.lf 82569181 82569181)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57281446 57281446) (.lf 60624351 63773612)) (.spT (.lf 57257537 57257537) (.lf 60594807 63744068))) (.lf 82542291 82542291)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57234698 57234698) (.lf 60594750 63714764)) (.spT (.lf 57212910 57212910) (.lf 60565220 63685234))) (.lf 82520925 82520925)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57192159 57192159) (.lf 60565235 63680416)) (.spT (.lf 57172428 57172428) (.lf 60535705 63650887))) (.lf 82504914 82504914)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57153702 57153702) (.lf 60535705 63611693)) (.spT (.lf 57135967 57135967) (.lf 60535705 63611693))) (.lf 82494100 82494100)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57119206 57119206) (.lf 60535705 63582364)) (.spT (.lf 57103407 57103407) (.lf 60535705 63552835))) (.lf 82488331 82488331)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57088554 57088554) (.lf 60506175 63548003)) (.spT (.lf 57074634 57074634) (.lf 60506175 63518473))) (.lf 82487461 82487461)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57061634 57061634) (.lf 60506175 63513641)) (.spT (.lf 57049541 57049541) (.lf 60506175 63484111))) (.lf 82491352 82491352)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57038341 57038341) (.lf 60506175 63479279)) (.spT (.lf 57028022 57028022) (.lf 60506175 63479279))) (.lf 82499872 82499872)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p12 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57018573 57018573) (.lf 60506175 63444632)) (.spT (.lf 57009980 57009980) (.lf 60506175 63444632))) (.lf 82512894 82512894)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p13 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57002233 57002233) (.lf 60506175 63415088)) (.spT (.lf 56995319 56995319) (.lf 60506175 63415088))) (.lf 82530299 82530299)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p14 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56989228 56989228) (.lf 60506175 63409968)) (.spT (.lf 56983948 56983948) (.lf 60506175 63409968))) (.lf 82551971 82551971)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_120_p15 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56979470 56979470) (.lf 60535719 63404848)) (.spT (.lf 56975782 56975782) (.lf 60535719 63404848))) (.lf 82577799 82577799)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_120 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57513326 57513326) (.lf 60772375 64028797)) (.spT (.lf 57480218 57480218) (.lf 60772375 64028797))) (.lf 82684789 82684789)) (.spT (.spC (.spT (.lf 57448328 57448328) (.lf 60742715 63965023)) (.spT (.lf 57417634 57417634) (.lf 60742715 63965023))) (.lf 82640241 82640241))) (.spC (.spT (.spC (.spT (.lf 57388117 57388117) (.lf 60713056 63901249)) (.spT (.lf 57359758 57359758) (.lf 60653939 63871690))) (.lf 82601769 82601769)) (.spT (.spC (.spT (.lf 57332539 57332539) (.lf 60653939 63837295)) (.spT (.lf 57306441 57306441) (.lf 60624380 63807737))) (.lf 82569181 82569181)))) (.spC (.spC (.spT (.spC (.spT (.lf 57281446 57281446) (.lf 60624351 63773612)) (.spT (.lf 57257537 57257537) (.lf 60594807 63744068))) (.lf 82542291 82542291)) (.spT (.spC (.spT (.lf 57234698 57234698) (.lf 60594750 63714764)) (.spT (.lf 57212910 57212910) (.lf 60565220 63685234))) (.lf 82520925 82520925))) (.spC (.spT (.spC (.spT (.lf 57192159 57192159) (.lf 60565235 63680416)) (.spT (.lf 57172428 57172428) (.lf 60535705 63650887))) (.lf 82504914 82504914)) (.spT (.spC (.spT (.lf 57153702 57153702) (.lf 60535705 63611693)) (.spT (.lf 57135967 57135967) (.lf 60535705 63611693))) (.lf 82494100 82494100))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57119206 57119206) (.lf 60535705 63582364)) (.spT (.lf 57103407 57103407) (.lf 60535705 63552835))) (.lf 82488331 82488331)) (.spT (.spC (.spT (.lf 57088554 57088554) (.lf 60506175 63548003)) (.spT (.lf 57074634 57074634) (.lf 60506175 63518473))) (.lf 82487461 82487461))) (.spC (.spT (.spC (.spT (.lf 57061634 57061634) (.lf 60506175 63513641)) (.spT (.lf 57049541 57049541) (.lf 60506175 63484111))) (.lf 82491352 82491352)) (.spT (.spC (.spT (.lf 57038341 57038341) (.lf 60506175 63479279)) (.spT (.lf 57028022 57028022) (.lf 60506175 63479279))) (.lf 82499872 82499872)))) (.spC (.spC (.spT (.spC (.spT (.lf 57018573 57018573) (.lf 60506175 63444632)) (.spT (.lf 57009980 57009980) (.lf 60506175 63444632))) (.lf 82512894 82512894)) (.spT (.spC (.spT (.lf 57002233 57002233) (.lf 60506175 63415088)) (.spT (.lf 56995319 56995319) (.lf 60506175 63415088))) (.lf 82530299 82530299))) (.spC (.spT (.spC (.spT (.lf 56989228 56989228) (.lf 60506175 63409968)) (.spT (.lf 56983948 56983948) (.lf 60506175 63409968))) (.lf 82551971 82551971)) (.spT (.spC (.spT (.lf 56979470 56979470) (.lf 60535719 63404848)) (.spT (.lf 56975782 56975782) (.lf 60535719 63404848))) (.lf 82577799 82577799)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p0 c4_B1a_sub_120_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p2 c4_B1a_sub_120_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p4 c4_B1a_sub_120_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p6 c4_B1a_sub_120_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p8 c4_B1a_sub_120_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p10 c4_B1a_sub_120_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p12 c4_B1a_sub_120_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) c4_B1a_sub_120_p14 c4_B1a_sub_120_p15))))

private theorem c4_B1a_sub_121_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104512828 104512828) (.lf 110521044 118091959)) (.spT (.lf 104326346 104326346) (.lf 110359385 117876413))) (.lf 154616012 154616012)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104152876 104152876) (.lf 110197831 117626716)) (.spT (.lf 103991875 103991875) (.lf 110090268 117411591))) (.lf 154239297 154239297)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103842830 103842830) (.lf 109983020 117225101)) (.spT (.lf 103705258 103705258) (.lf 109875615 117063993))) (.lf 153929413 153929413)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103578705 103578705) (.lf 109768367 116930892)) (.spT (.lf 103462741 103462741) (.lf 109714743 116716396))) (.lf 153681087 153681087)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103356960 103356960) (.lf 109661301 116645641)) (.spT (.lf 103260978 103260978) (.lf 109607730 116484926))) (.lf 153489628 153489628)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103174433 103174433) (.lf 109554236 116413554)) (.spT (.lf 103096982 103096982) (.lf 109447145 116252918))) (.lf 153350854 153350854)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103028300 103028300) (.lf 109447250 116181638)) (.spT (.lf 102968078 102968078) (.lf 109393730 116074599))) (.lf 153261020 153261020)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102916024 102916024) (.lf 109393730 116046612)) (.spT (.lf 102871861 102871861) (.lf 109393730 115939573))) (.lf 153216769 153216769)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102835325 102835325) (.lf 109339794 115867492)) (.spT (.lf 102806167 102806167) (.lf 109339794 115867492))) (.lf 153215080 153215080)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102784149 102784149) (.lf 109317986 115825402)) (.spT (.lf 102769044 102769044) (.lf 109424637 115825402))) (.lf 153253233 153253233)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102760638 102760638) (.lf 109478041 115752332)) (.spT (.lf 102758725 102758725) (.lf 109478041 115752332))) (.lf 153328768 153328768)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102763112 102763112) (.lf 109478198 115731982)) (.spT (.lf 102773611 102773611) (.lf 109478198 115731982))) (.lf 153439461 153439461)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p12 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102790045 102790045) (.lf 109638279 115764161)) (.spT (.lf 102812247 102812247) (.lf 109638279 115764161))) (.lf 153583294 153583294)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p13 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102840053 102840053) (.lf 109745348 115699797)) (.spT (.lf 102873311 102873311) (.lf 109745348 115699797))) (.lf 153758433 153758433)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p14 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102911874 102911874) (.lf 109852626 115785164)) (.spT (.lf 102955601 102955601) (.lf 109959904 115785164))) (.lf 153963210 153963210)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_121_p15 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103004357 103004357) (.lf 110013701 115841161)) (.spT (.lf 103058016 103058016) (.lf 110121136 115894879))) (.lf 154196106 154196106)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_121 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104512828 104512828) (.lf 110521044 118091959)) (.spT (.lf 104326346 104326346) (.lf 110359385 117876413))) (.lf 154616012 154616012)) (.spT (.spC (.spT (.lf 104152876 104152876) (.lf 110197831 117626716)) (.spT (.lf 103991875 103991875) (.lf 110090268 117411591))) (.lf 154239297 154239297))) (.spC (.spT (.spC (.spT (.lf 103842830 103842830) (.lf 109983020 117225101)) (.spT (.lf 103705258 103705258) (.lf 109875615 117063993))) (.lf 153929413 153929413)) (.spT (.spC (.spT (.lf 103578705 103578705) (.lf 109768367 116930892)) (.spT (.lf 103462741 103462741) (.lf 109714743 116716396))) (.lf 153681087 153681087)))) (.spC (.spC (.spT (.spC (.spT (.lf 103356960 103356960) (.lf 109661301 116645641)) (.spT (.lf 103260978 103260978) (.lf 109607730 116484926))) (.lf 153489628 153489628)) (.spT (.spC (.spT (.lf 103174433 103174433) (.lf 109554236 116413554)) (.spT (.lf 103096982 103096982) (.lf 109447145 116252918))) (.lf 153350854 153350854))) (.spC (.spT (.spC (.spT (.lf 103028300 103028300) (.lf 109447250 116181638)) (.spT (.lf 102968078 102968078) (.lf 109393730 116074599))) (.lf 153261020 153261020)) (.spT (.spC (.spT (.lf 102916024 102916024) (.lf 109393730 116046612)) (.spT (.lf 102871861 102871861) (.lf 109393730 115939573))) (.lf 153216769 153216769))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102835325 102835325) (.lf 109339794 115867492)) (.spT (.lf 102806167 102806167) (.lf 109339794 115867492))) (.lf 153215080 153215080)) (.spT (.spC (.spT (.lf 102784149 102784149) (.lf 109317986 115825402)) (.spT (.lf 102769044 102769044) (.lf 109424637 115825402))) (.lf 153253233 153253233))) (.spC (.spT (.spC (.spT (.lf 102760638 102760638) (.lf 109478041 115752332)) (.spT (.lf 102758725 102758725) (.lf 109478041 115752332))) (.lf 153328768 153328768)) (.spT (.spC (.spT (.lf 102763112 102763112) (.lf 109478198 115731982)) (.spT (.lf 102773611 102773611) (.lf 109478198 115731982))) (.lf 153439461 153439461)))) (.spC (.spC (.spT (.spC (.spT (.lf 102790045 102790045) (.lf 109638279 115764161)) (.spT (.lf 102812247 102812247) (.lf 109638279 115764161))) (.lf 153583294 153583294)) (.spT (.spC (.spT (.lf 102840053 102840053) (.lf 109745348 115699797)) (.spT (.lf 102873311 102873311) (.lf 109745348 115699797))) (.lf 153758433 153758433))) (.spC (.spT (.spC (.spT (.lf 102911874 102911874) (.lf 109852626 115785164)) (.spT (.lf 102955601 102955601) (.lf 109959904 115785164))) (.lf 153963210 153963210)) (.spT (.spC (.spT (.lf 103004357 103004357) (.lf 110013701 115841161)) (.spT (.lf 103058016 103058016) (.lf 110121136 115894879))) (.lf 154196106 154196106)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p0 c4_B1a_sub_121_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p2 c4_B1a_sub_121_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p4 c4_B1a_sub_121_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p6 c4_B1a_sub_121_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p8 c4_B1a_sub_121_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p10 c4_B1a_sub_121_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p12 c4_B1a_sub_121_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B1a_sub_121_p14 c4_B1a_sub_121_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57513326 57513326) (.lf 60772375 64028797)) (.spT (.lf 57480218 57480218) (.lf 60772375 64028797))) (.lf 82684789 82684789)) (.spT (.spC (.spT (.lf 57448328 57448328) (.lf 60742715 63965023)) (.spT (.lf 57417634 57417634) (.lf 60742715 63965023))) (.lf 82640241 82640241))) (.spC (.spT (.spC (.spT (.lf 57388117 57388117) (.lf 60713056 63901249)) (.spT (.lf 57359758 57359758) (.lf 60653939 63871690))) (.lf 82601769 82601769)) (.spT (.spC (.spT (.lf 57332539 57332539) (.lf 60653939 63837295)) (.spT (.lf 57306441 57306441) (.lf 60624380 63807737))) (.lf 82569181 82569181)))) (.spC (.spC (.spT (.spC (.spT (.lf 57281446 57281446) (.lf 60624351 63773612)) (.spT (.lf 57257537 57257537) (.lf 60594807 63744068))) (.lf 82542291 82542291)) (.spT (.spC (.spT (.lf 57234698 57234698) (.lf 60594750 63714764)) (.spT (.lf 57212910 57212910) (.lf 60565220 63685234))) (.lf 82520925 82520925))) (.spC (.spT (.spC (.spT (.lf 57192159 57192159) (.lf 60565235 63680416)) (.spT (.lf 57172428 57172428) (.lf 60535705 63650887))) (.lf 82504914 82504914)) (.spT (.spC (.spT (.lf 57153702 57153702) (.lf 60535705 63611693)) (.spT (.lf 57135967 57135967) (.lf 60535705 63611693))) (.lf 82494100 82494100))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57119206 57119206) (.lf 60535705 63582364)) (.spT (.lf 57103407 57103407) (.lf 60535705 63552835))) (.lf 82488331 82488331)) (.spT (.spC (.spT (.lf 57088554 57088554) (.lf 60506175 63548003)) (.spT (.lf 57074634 57074634) (.lf 60506175 63518473))) (.lf 82487461 82487461))) (.spC (.spT (.spC (.spT (.lf 57061634 57061634) (.lf 60506175 63513641)) (.spT (.lf 57049541 57049541) (.lf 60506175 63484111))) (.lf 82491352 82491352)) (.spT (.spC (.spT (.lf 57038341 57038341) (.lf 60506175 63479279)) (.spT (.lf 57028022 57028022) (.lf 60506175 63479279))) (.lf 82499872 82499872)))) (.spC (.spC (.spT (.spC (.spT (.lf 57018573 57018573) (.lf 60506175 63444632)) (.spT (.lf 57009980 57009980) (.lf 60506175 63444632))) (.lf 82512894 82512894)) (.spT (.spC (.spT (.lf 57002233 57002233) (.lf 60506175 63415088)) (.spT (.lf 56995319 56995319) (.lf 60506175 63415088))) (.lf 82530299 82530299))) (.spC (.spT (.spC (.spT (.lf 56989228 56989228) (.lf 60506175 63409968)) (.spT (.lf 56983948 56983948) (.lf 60506175 63409968))) (.lf 82551971 82551971)) (.spT (.spC (.spT (.lf 56979470 56979470) (.lf 60535719 63404848)) (.spT (.lf 56975782 56975782) (.lf 60535719 63404848))) (.lf 82577799 82577799)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104512828 104512828) (.lf 110521044 118091959)) (.spT (.lf 104326346 104326346) (.lf 110359385 117876413))) (.lf 154616012 154616012)) (.spT (.spC (.spT (.lf 104152876 104152876) (.lf 110197831 117626716)) (.spT (.lf 103991875 103991875) (.lf 110090268 117411591))) (.lf 154239297 154239297))) (.spC (.spT (.spC (.spT (.lf 103842830 103842830) (.lf 109983020 117225101)) (.spT (.lf 103705258 103705258) (.lf 109875615 117063993))) (.lf 153929413 153929413)) (.spT (.spC (.spT (.lf 103578705 103578705) (.lf 109768367 116930892)) (.spT (.lf 103462741 103462741) (.lf 109714743 116716396))) (.lf 153681087 153681087)))) (.spC (.spC (.spT (.spC (.spT (.lf 103356960 103356960) (.lf 109661301 116645641)) (.spT (.lf 103260978 103260978) (.lf 109607730 116484926))) (.lf 153489628 153489628)) (.spT (.spC (.spT (.lf 103174433 103174433) (.lf 109554236 116413554)) (.spT (.lf 103096982 103096982) (.lf 109447145 116252918))) (.lf 153350854 153350854))) (.spC (.spT (.spC (.spT (.lf 103028300 103028300) (.lf 109447250 116181638)) (.spT (.lf 102968078 102968078) (.lf 109393730 116074599))) (.lf 153261020 153261020)) (.spT (.spC (.spT (.lf 102916024 102916024) (.lf 109393730 116046612)) (.spT (.lf 102871861 102871861) (.lf 109393730 115939573))) (.lf 153216769 153216769))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102835325 102835325) (.lf 109339794 115867492)) (.spT (.lf 102806167 102806167) (.lf 109339794 115867492))) (.lf 153215080 153215080)) (.spT (.spC (.spT (.lf 102784149 102784149) (.lf 109317986 115825402)) (.spT (.lf 102769044 102769044) (.lf 109424637 115825402))) (.lf 153253233 153253233))) (.spC (.spT (.spC (.spT (.lf 102760638 102760638) (.lf 109478041 115752332)) (.spT (.lf 102758725 102758725) (.lf 109478041 115752332))) (.lf 153328768 153328768)) (.spT (.spC (.spT (.lf 102763112 102763112) (.lf 109478198 115731982)) (.spT (.lf 102773611 102773611) (.lf 109478198 115731982))) (.lf 153439461 153439461)))) (.spC (.spC (.spT (.spC (.spT (.lf 102790045 102790045) (.lf 109638279 115764161)) (.spT (.lf 102812247 102812247) (.lf 109638279 115764161))) (.lf 153583294 153583294)) (.spT (.spC (.spT (.lf 102840053 102840053) (.lf 109745348 115699797)) (.spT (.lf 102873311 102873311) (.lf 109745348 115699797))) (.lf 153758433 153758433))) (.spC (.spT (.spC (.spT (.lf 102911874 102911874) (.lf 109852626 115785164)) (.spT (.lf 102955601 102955601) (.lf 109959904 115785164))) (.lf 153963210 153963210)) (.spT (.spC (.spT (.lf 103004357 103004357) (.lf 110013701 115841161)) (.spT (.lf 103058016 103058016) (.lf 110121136 115894879))) (.lf 154196106 154196106)))))) = true) :=
  ⟨c4_B1a_sub_120, c4_B1a_sub_121⟩
