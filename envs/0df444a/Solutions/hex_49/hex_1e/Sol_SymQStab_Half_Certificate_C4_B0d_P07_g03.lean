-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:04.080526+00:00
-- url     : https://prove2.me/submissions/ac8aa372-7d69-4ba6-830a-17756f60763a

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_128_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103944959 103944959) (.lf 110862249 116717012)) (.spT (.lf 103759490 103759490) (.lf 110754090 116500696))) (.lf 153775908 153775908)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103586963 103586963) (.lf 110537985 116300947)) (.spT (.lf 103426836 103426836) (.lf 110430037 116085052))) (.lf 153401240 153401240)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103278601 103278601) (.lf 110322300 115907338)) (.spT (.lf 103141777 103141777) (.lf 110214564 115745733))) (.lf 153093039 153093039)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103015911 103015911) (.lf 110107037 115577552)) (.spT (.lf 102900577 102900577) (.lf 109999511 115416262))) (.lf 152846062 152846062)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102795371 102795371) (.lf 109946271 115335730)) (.spT (.lf 102699911 102699911) (.lf 109892534 115228255))) (.lf 152655644 152655644)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102613836 102613836) (.lf 109838954 115112818)) (.spT (.lf 102536806 102536806) (.lf 109785270 115005449))) (.lf 152517624 152517624)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102468497 102468497) (.lf 109678083 114880189)) (.spT (.lf 102408602 102408602) (.lf 109678083 114826530))) (.lf 152428278 152428278)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102356831 102356831) (.lf 109709097 114753673)) (.spT (.lf 102312908 102312908) (.lf 109655685 114700260))) (.lf 152384267 152384267)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102276571 102276571) (.lf 109601959 114628137)) (.spT (.lf 102247571 102247571) (.lf 109601959 114628137))) (.lf 152382588 152382588)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102225672 102225672) (.lf 109655476 114564659)) (.spT (.lf 102210650 102210650) (.lf 109655476 114564659))) (.lf 152420533 152420533)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102202289 102202289) (.lf 109655606 114501114)) (.spT (.lf 102200387 102200387) (.lf 109709071 114501114))) (.lf 152495658 152495658)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102204750 102204750) (.lf 109709228 114480901)) (.spT (.lf 102215191 102215191) (.lf 109762744 114480901))) (.lf 152605750 152605750)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p12 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102231537 102231537) (.lf 109816340 114523757)) (.spT (.lf 102253617 102253617) (.lf 109869909 114523757))) (.lf 152748801 152748801)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p13 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102281273 102281273) (.lf 109923713 114556621)) (.spT (.lf 102314350 102314350) (.lf 109977361 114556621))) (.lf 152922988 152922988)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p14 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102352703 102352703) (.lf 110030930 114599080)) (.spT (.lf 102396192 102396192) (.lf 110138382 114652806))) (.lf 153126653 153126653)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_128_p15 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102444684 102444684) (.lf 110192265 114695406)) (.spT (.lf 102498051 102498051) (.lf 110299875 114749211))) (.lf 153358283 153358283)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_128 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103944959 103944959) (.lf 110862249 116717012)) (.spT (.lf 103759490 103759490) (.lf 110754090 116500696))) (.lf 153775908 153775908)) (.spT (.spC (.spT (.lf 103586963 103586963) (.lf 110537985 116300947)) (.spT (.lf 103426836 103426836) (.lf 110430037 116085052))) (.lf 153401240 153401240))) (.spC (.spT (.spC (.spT (.lf 103278601 103278601) (.lf 110322300 115907338)) (.spT (.lf 103141777 103141777) (.lf 110214564 115745733))) (.lf 153093039 153093039)) (.spT (.spC (.spT (.lf 103015911 103015911) (.lf 110107037 115577552)) (.spT (.lf 102900577 102900577) (.lf 109999511 115416262))) (.lf 152846062 152846062)))) (.spC (.spC (.spT (.spC (.spT (.lf 102795371 102795371) (.lf 109946271 115335730)) (.spT (.lf 102699911 102699911) (.lf 109892534 115228255))) (.lf 152655644 152655644)) (.spT (.spC (.spT (.lf 102613836 102613836) (.lf 109838954 115112818)) (.spT (.lf 102536806 102536806) (.lf 109785270 115005449))) (.lf 152517624 152517624))) (.spC (.spT (.spC (.spT (.lf 102468497 102468497) (.lf 109678083 114880189)) (.spT (.lf 102408602 102408602) (.lf 109678083 114826530))) (.lf 152428278 152428278)) (.spT (.spC (.spT (.lf 102356831 102356831) (.lf 109709097 114753673)) (.spT (.lf 102312908 102312908) (.lf 109655685 114700260))) (.lf 152384267 152384267))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102276571 102276571) (.lf 109601959 114628137)) (.spT (.lf 102247571 102247571) (.lf 109601959 114628137))) (.lf 152382588 152382588)) (.spT (.spC (.spT (.lf 102225672 102225672) (.lf 109655476 114564659)) (.spT (.lf 102210650 102210650) (.lf 109655476 114564659))) (.lf 152420533 152420533))) (.spC (.spT (.spC (.spT (.lf 102202289 102202289) (.lf 109655606 114501114)) (.spT (.lf 102200387 102200387) (.lf 109709071 114501114))) (.lf 152495658 152495658)) (.spT (.spC (.spT (.lf 102204750 102204750) (.lf 109709228 114480901)) (.spT (.lf 102215191 102215191) (.lf 109762744 114480901))) (.lf 152605750 152605750)))) (.spC (.spC (.spT (.spC (.spT (.lf 102231537 102231537) (.lf 109816340 114523757)) (.spT (.lf 102253617 102253617) (.lf 109869909 114523757))) (.lf 152748801 152748801)) (.spT (.spC (.spT (.lf 102281273 102281273) (.lf 109923713 114556621)) (.spT (.lf 102314350 102314350) (.lf 109977361 114556621))) (.lf 152922988 152922988))) (.spC (.spT (.spC (.spT (.lf 102352703 102352703) (.lf 110030930 114599080)) (.spT (.lf 102396192 102396192) (.lf 110138382 114652806))) (.lf 153126653 153126653)) (.spT (.spC (.spT (.lf 102444684 102444684) (.lf 110192265 114695406)) (.spT (.lf 102498051 102498051) (.lf 110299875 114749211))) (.lf 153358283 153358283)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p0 c4_B0d_sub_128_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p2 c4_B0d_sub_128_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p4 c4_B0d_sub_128_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p6 c4_B0d_sub_128_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p8 c4_B0d_sub_128_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p10 c4_B0d_sub_128_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p12 c4_B0d_sub_128_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B0d_sub_128_p14 c4_B0d_sub_128_p15))))

private theorem c4_B0d_sub_129_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193716177 193716177) (.lf 206521236 220098768)) (.spT (.lf 193317926 193317926) (.lf 206319850 219595303))) (.spC (.lf 282119263 303133156) (.lf 282119263 303133156))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193000438 193000438) (.lf 206017771 219088015)) (.spT (.lf 192757349 192757349) (.lf 205917275 218686029))) (.spC (.lf 282045214 302336316) (.lf 282045214 302336316))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192583003 192583003) (.lf 205816925 218492973)) (.spT (.lf 192472354 192472354) (.lf 205917422 218191484))) (.spC (.lf 282045416 301741334) (.lf 282045416 301741334))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192420887 192420887) (.lf 205917422 218113674)) (.spT (.lf 192424557 192424557) (.lf 206018017 218013080))) (.spC (.lf 282320986 301543967) (.lf 282320986 301543967))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192479723 192479723) (.lf 206214842 218078818)) (.spT (.lf 192583108 192583108) (.lf 206416421 217978029))) (.spC (.lf 282866947 301621922) (.lf 282866947 301621922))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192731751 192731751) (.lf 206820169 218166319)) (.spT (.lf 192922972 192922972) (.lf 207022340 218267404))) (.spC (.lf 283697280 302104413) (.lf 283697280 302104413))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193154345 193154345) (.lf 207425695 218429530)) (.spT (.lf 193423664 193423664) (.lf 207730136 218632491))) (.spC (.lf 284806289 302748368) (.lf 284806289 302748368))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_129_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193728923 193728923) (.lf 208339018 218967724)) (.spT (.lf 194068296 194068296) (.lf 208644799 219273506))) (.spC (.lf 286060329 303657829) (.lf 286060329 303657829))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_129 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 193716177 193716177) (.lf 206521236 220098768)) (.spT (.lf 193317926 193317926) (.lf 206319850 219595303))) (.spC (.lf 282119263 303133156) (.lf 282119263 303133156))) (.spT (.spC (.spT (.lf 193000438 193000438) (.lf 206017771 219088015)) (.spT (.lf 192757349 192757349) (.lf 205917275 218686029))) (.spC (.lf 282045214 302336316) (.lf 282045214 302336316)))) (.spC (.spT (.spC (.spT (.lf 192583003 192583003) (.lf 205816925 218492973)) (.spT (.lf 192472354 192472354) (.lf 205917422 218191484))) (.spC (.lf 282045416 301741334) (.lf 282045416 301741334))) (.spT (.spC (.spT (.lf 192420887 192420887) (.lf 205917422 218113674)) (.spT (.lf 192424557 192424557) (.lf 206018017 218013080))) (.spC (.lf 282320986 301543967) (.lf 282320986 301543967))))) (.spC (.spC (.spT (.spC (.spT (.lf 192479723 192479723) (.lf 206214842 218078818)) (.spT (.lf 192583108 192583108) (.lf 206416421 217978029))) (.spC (.lf 282866947 301621922) (.lf 282866947 301621922))) (.spT (.spC (.spT (.lf 192731751 192731751) (.lf 206820169 218166319)) (.spT (.lf 192922972 192922972) (.lf 207022340 218267404))) (.spC (.lf 283697280 302104413) (.lf 283697280 302104413)))) (.spC (.spT (.spC (.spT (.lf 193154345 193154345) (.lf 207425695 218429530)) (.spT (.lf 193423664 193423664) (.lf 207730136 218632491))) (.spC (.lf 284806289 302748368) (.lf 284806289 302748368))) (.spT (.spC (.spT (.lf 193728923 193728923) (.lf 208339018 218967724)) (.spT (.lf 194068296 194068296) (.lf 208644799 219273506))) (.spC (.lf 286060329 303657829) (.lf 286060329 303657829)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B0d_sub_129_p0 c4_B0d_sub_129_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B0d_sub_129_p2 c4_B0d_sub_129_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B0d_sub_129_p4 c4_B0d_sub_129_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B0d_sub_129_p6 c4_B0d_sub_129_p7)))

private theorem c4_B0d_sub_130_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 356973282 387557028) (.lf 393901553 429870671)) (.spT (.lf 356798894 386038269) (.lf 393709124 428331242))) (.spC (.lf 540054715 599550024) (.lf 540054715 599550024))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_130_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 356972259 385181166) (.lf 393900424 427494688)) (.spT (.lf 357074687 384884803) (.lf 394864449 427301883))) (.spC (.lf 541110541 597891380) (.lf 541110541 597891380))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_130_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 358882351 385598911) (.lf 396008111 427365392)) (.spT (.lf 360113810 386037960) (.lf 397366962 427947757))) (.spC (.lf 544805930 597085208) (.lf 544805930 597085208))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_130_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 361690215 386747994) (.lf 399106444 428841252)) (.spT (.lf 363466690 388109447) (.lf 401066692 430409450))) (.spC (.lf 548535405 599150481) (.lf 550147165 600224988))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_130 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 356973282 387557028) (.lf 393901553 429870671)) (.spT (.lf 356798894 386038269) (.lf 393709124 428331242))) (.spC (.lf 540054715 599550024) (.lf 540054715 599550024))) (.spT (.spC (.spT (.lf 356972259 385181166) (.lf 393900424 427494688)) (.spT (.lf 357074687 384884803) (.lf 394864449 427301883))) (.spC (.lf 541110541 597891380) (.lf 541110541 597891380)))) (.spC (.spT (.spC (.spT (.lf 358882351 385598911) (.lf 396008111 427365392)) (.spT (.lf 360113810 386037960) (.lf 397366962 427947757))) (.spC (.lf 544805930 597085208) (.lf 544805930 597085208))) (.spT (.spC (.spT (.lf 361690215 386747994) (.lf 399106444 428841252)) (.spT (.lf 363466690 388109447) (.lf 401066692 430409450))) (.spC (.lf 548535405 599150481) (.lf 550147165 600224988))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B0d_sub_130_p0 c4_B0d_sub_130_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B0d_sub_130_p2 c4_B0d_sub_130_p3))

private theorem c4_B0d_sub_131_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 682402669 771925056) (.lf 823589428 943996419)) (.spT (.lf 683738095 769547768) (.lf 822254002 940482292))) (.spC (.spT (.lf 959421353 1119597175) (.lf 1027664712 1207912111)) (.spT (.lf 957551136 1116263650) (.lf 1025661467 1204406432)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_131_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 689069960 768814245) (.lf 828666030 941081735)) (.spT (.lf 695845476 772457545) (.lf 839813505 944919247))) (.spC (.spT (.lf 965967112 1114769858) (.lf 1034676070 1203687332)) (.spT (.lf 976404871 1119927198) (.lf 1045856263 1205720095)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_131 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 682402669 771925056) (.lf 823589428 943996419)) (.spT (.lf 683738095 769547768) (.lf 822254002 940482292))) (.spC (.spT (.lf 959421353 1119597175) (.lf 1027664712 1207912111)) (.spT (.lf 957551136 1116263650) (.lf 1025661467 1204406432)))) (.spT (.spC (.spT (.lf 689069960 768814245) (.lf 828666030 941081735)) (.spT (.lf 695845476 772457545) (.lf 839813505 944919247))) (.spC (.spT (.lf 965967112 1114769858) (.lf 1034676070 1203687332)) (.spT (.lf 976404871 1119927198) (.lf 1045856263 1205720095))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B0d_sub_131_p0 c4_B0d_sub_131_p1)

private theorem c4_B0d_sub_132_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1285560075 1558740702) (.lf 1285560075 1558740702)) (.lf 1527289320 1915840723)) (.spT (.spC (.lf 1300714025 1553937633) (.lf 1300714025 1553937633)) (.lf 1545292731 1904129871))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_132_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1747872702 2273321653) (.lf 1958197633 2635950844)) (.spT (.lf 1768516868 2245624778) (.lf 1981325952 2594191380))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_132 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1285560075 1558740702) (.lf 1285560075 1558740702)) (.lf 1527289320 1915840723)) (.spT (.spC (.lf 1300714025 1553937633) (.lf 1300714025 1553937633)) (.lf 1545292731 1904129871))) (.spC (.spT (.lf 1747872702 2273321653) (.lf 1958197633 2635950844)) (.spT (.lf 1768516868 2245624778) (.lf 1981325952 2594191380)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0d_sub_132_p0 c4_B0d_sub_132_p1)

theorem c4_B0d_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103944959 103944959) (.lf 110862249 116717012)) (.spT (.lf 103759490 103759490) (.lf 110754090 116500696))) (.lf 153775908 153775908)) (.spT (.spC (.spT (.lf 103586963 103586963) (.lf 110537985 116300947)) (.spT (.lf 103426836 103426836) (.lf 110430037 116085052))) (.lf 153401240 153401240))) (.spC (.spT (.spC (.spT (.lf 103278601 103278601) (.lf 110322300 115907338)) (.spT (.lf 103141777 103141777) (.lf 110214564 115745733))) (.lf 153093039 153093039)) (.spT (.spC (.spT (.lf 103015911 103015911) (.lf 110107037 115577552)) (.spT (.lf 102900577 102900577) (.lf 109999511 115416262))) (.lf 152846062 152846062)))) (.spC (.spC (.spT (.spC (.spT (.lf 102795371 102795371) (.lf 109946271 115335730)) (.spT (.lf 102699911 102699911) (.lf 109892534 115228255))) (.lf 152655644 152655644)) (.spT (.spC (.spT (.lf 102613836 102613836) (.lf 109838954 115112818)) (.spT (.lf 102536806 102536806) (.lf 109785270 115005449))) (.lf 152517624 152517624))) (.spC (.spT (.spC (.spT (.lf 102468497 102468497) (.lf 109678083 114880189)) (.spT (.lf 102408602 102408602) (.lf 109678083 114826530))) (.lf 152428278 152428278)) (.spT (.spC (.spT (.lf 102356831 102356831) (.lf 109709097 114753673)) (.spT (.lf 102312908 102312908) (.lf 109655685 114700260))) (.lf 152384267 152384267))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102276571 102276571) (.lf 109601959 114628137)) (.spT (.lf 102247571 102247571) (.lf 109601959 114628137))) (.lf 152382588 152382588)) (.spT (.spC (.spT (.lf 102225672 102225672) (.lf 109655476 114564659)) (.spT (.lf 102210650 102210650) (.lf 109655476 114564659))) (.lf 152420533 152420533))) (.spC (.spT (.spC (.spT (.lf 102202289 102202289) (.lf 109655606 114501114)) (.spT (.lf 102200387 102200387) (.lf 109709071 114501114))) (.lf 152495658 152495658)) (.spT (.spC (.spT (.lf 102204750 102204750) (.lf 109709228 114480901)) (.spT (.lf 102215191 102215191) (.lf 109762744 114480901))) (.lf 152605750 152605750)))) (.spC (.spC (.spT (.spC (.spT (.lf 102231537 102231537) (.lf 109816340 114523757)) (.spT (.lf 102253617 102253617) (.lf 109869909 114523757))) (.lf 152748801 152748801)) (.spT (.spC (.spT (.lf 102281273 102281273) (.lf 109923713 114556621)) (.spT (.lf 102314350 102314350) (.lf 109977361 114556621))) (.lf 152922988 152922988))) (.spC (.spT (.spC (.spT (.lf 102352703 102352703) (.lf 110030930 114599080)) (.spT (.lf 102396192 102396192) (.lf 110138382 114652806))) (.lf 153126653 153126653)) (.spT (.spC (.spT (.lf 102444684 102444684) (.lf 110192265 114695406)) (.spT (.lf 102498051 102498051) (.lf 110299875 114749211))) (.lf 153358283 153358283)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 193716177 193716177) (.lf 206521236 220098768)) (.spT (.lf 193317926 193317926) (.lf 206319850 219595303))) (.spC (.lf 282119263 303133156) (.lf 282119263 303133156))) (.spT (.spC (.spT (.lf 193000438 193000438) (.lf 206017771 219088015)) (.spT (.lf 192757349 192757349) (.lf 205917275 218686029))) (.spC (.lf 282045214 302336316) (.lf 282045214 302336316)))) (.spC (.spT (.spC (.spT (.lf 192583003 192583003) (.lf 205816925 218492973)) (.spT (.lf 192472354 192472354) (.lf 205917422 218191484))) (.spC (.lf 282045416 301741334) (.lf 282045416 301741334))) (.spT (.spC (.spT (.lf 192420887 192420887) (.lf 205917422 218113674)) (.spT (.lf 192424557 192424557) (.lf 206018017 218013080))) (.spC (.lf 282320986 301543967) (.lf 282320986 301543967))))) (.spC (.spC (.spT (.spC (.spT (.lf 192479723 192479723) (.lf 206214842 218078818)) (.spT (.lf 192583108 192583108) (.lf 206416421 217978029))) (.spC (.lf 282866947 301621922) (.lf 282866947 301621922))) (.spT (.spC (.spT (.lf 192731751 192731751) (.lf 206820169 218166319)) (.spT (.lf 192922972 192922972) (.lf 207022340 218267404))) (.spC (.lf 283697280 302104413) (.lf 283697280 302104413)))) (.spC (.spT (.spC (.spT (.lf 193154345 193154345) (.lf 207425695 218429530)) (.spT (.lf 193423664 193423664) (.lf 207730136 218632491))) (.spC (.lf 284806289 302748368) (.lf 284806289 302748368))) (.spT (.spC (.spT (.lf 193728923 193728923) (.lf 208339018 218967724)) (.spT (.lf 194068296 194068296) (.lf 208644799 219273506))) (.spC (.lf 286060329 303657829) (.lf 286060329 303657829)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 356973282 387557028) (.lf 393901553 429870671)) (.spT (.lf 356798894 386038269) (.lf 393709124 428331242))) (.spC (.lf 540054715 599550024) (.lf 540054715 599550024))) (.spT (.spC (.spT (.lf 356972259 385181166) (.lf 393900424 427494688)) (.spT (.lf 357074687 384884803) (.lf 394864449 427301883))) (.spC (.lf 541110541 597891380) (.lf 541110541 597891380)))) (.spC (.spT (.spC (.spT (.lf 358882351 385598911) (.lf 396008111 427365392)) (.spT (.lf 360113810 386037960) (.lf 397366962 427947757))) (.spC (.lf 544805930 597085208) (.lf 544805930 597085208))) (.spT (.spC (.spT (.lf 361690215 386747994) (.lf 399106444 428841252)) (.spT (.lf 363466690 388109447) (.lf 401066692 430409450))) (.spC (.lf 548535405 599150481) (.lf 550147165 600224988))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 682402669 771925056) (.lf 823589428 943996419)) (.spT (.lf 683738095 769547768) (.lf 822254002 940482292))) (.spC (.spT (.lf 959421353 1119597175) (.lf 1027664712 1207912111)) (.spT (.lf 957551136 1116263650) (.lf 1025661467 1204406432)))) (.spT (.spC (.spT (.lf 689069960 768814245) (.lf 828666030 941081735)) (.spT (.lf 695845476 772457545) (.lf 839813505 944919247))) (.spC (.spT (.lf 965967112 1114769858) (.lf 1034676070 1203687332)) (.spT (.lf 976404871 1119927198) (.lf 1045856263 1205720095))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1285560075 1558740702) (.lf 1285560075 1558740702)) (.lf 1527289320 1915840723)) (.spT (.spC (.lf 1300714025 1553937633) (.lf 1300714025 1553937633)) (.lf 1545292731 1904129871))) (.spC (.spT (.lf 1747872702 2273321653) (.lf 1958197633 2635950844)) (.spT (.lf 1768516868 2245624778) (.lf 1981325952 2594191380)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0d_sub_128, c4_B0d_sub_129, c4_B0d_sub_130, c4_B0d_sub_131, c4_B0d_sub_132, c4_B0d_bot_s1_2⟩
