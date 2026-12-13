-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P07_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:21.403526+00:00
-- url     : https://prove2.me/submissions/0bdac65d-8778-4721-ada7-381148e189c8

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

private theorem c4_B1a_sub_134_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13582510 13582510) (.lf 14648949 15138168)) (.spT (.lf 13569879 13569879) (.lf 14641796 15123862))) (.lf 20301166 20301166)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13557308 13557308) (.lf 14627512 15115538)) (.spT (.lf 13544798 13544798) (.lf 14620366 15101246))) (.lf 20283003 20283003)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25681150 25681150) (.lf 27835165 28784427)) (.spT (.lf 25668570 25668570) (.lf 27821574 28770835))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13532348 13532348) (.lf 14606095 15091803)) (.spT (.lf 13519958 13519958) (.lf 14598956 15077525))) (.lf 20265117 20265117)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13507627 13507627) (.lf 14586671 15058200)) (.spT (.lf 13495355 13495355) (.lf 14572440 15051085))) (.lf 20247504 20247504)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25656294 25656294) (.lf 27821574 28759645)) (.spT (.lf 25644321 25644321) (.lf 27807996 28746066))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13483142 13483142) (.lf 14567147 15033897)) (.spT (.lf 13470988 13470988) (.lf 14552963 15026805))) (.lf 20230163 20230163)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13458892 13458892) (.lf 14545822 15018423)) (.spT (.lf 13446853 13446853) (.lf 14538737 15004253))) (.lf 20213090 20213090)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25632647 25632647) (.lf 27797637 28735544)) (.spT (.lf 25621270 25621270) (.lf 27797637 28721958))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13434873 13434873) (.lf 14528191 14994773)) (.spT (.lf 13422949 13422949) (.lf 14514044 14980626))) (.lf 20196283 20196283)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13411083 13411083) (.lf 14499908 14965248)) (.spT (.lf 13399273 13399273) (.lf 14492839 14958178))) (.lf 20179739 20179739)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_134_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25610186 25610186) (.lf 27800787 28713867)) (.spT (.lf 25599394 25599394) (.lf 27800787 28713867))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_134 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13582510 13582510) (.lf 14648949 15138168)) (.spT (.lf 13569879 13569879) (.lf 14641796 15123862))) (.lf 20301166 20301166)) (.spT (.spC (.spT (.lf 13557308 13557308) (.lf 14627512 15115538)) (.spT (.lf 13544798 13544798) (.lf 14620366 15101246))) (.lf 20283003 20283003))) (.spC (.spT (.lf 25681150 25681150) (.lf 27835165 28784427)) (.spT (.lf 25668570 25668570) (.lf 27821574 28770835)))) (.spT (.spC (.spT (.spC (.spT (.lf 13532348 13532348) (.lf 14606095 15091803)) (.spT (.lf 13519958 13519958) (.lf 14598956 15077525))) (.lf 20265117 20265117)) (.spT (.spC (.spT (.lf 13507627 13507627) (.lf 14586671 15058200)) (.spT (.lf 13495355 13495355) (.lf 14572440 15051085))) (.lf 20247504 20247504))) (.spC (.spT (.lf 25656294 25656294) (.lf 27821574 28759645)) (.spT (.lf 25644321 25644321) (.lf 27807996 28746066))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13483142 13483142) (.lf 14567147 15033897)) (.spT (.lf 13470988 13470988) (.lf 14552963 15026805))) (.lf 20230163 20230163)) (.spT (.spC (.spT (.lf 13458892 13458892) (.lf 14545822 15018423)) (.spT (.lf 13446853 13446853) (.lf 14538737 15004253))) (.lf 20213090 20213090))) (.spC (.spT (.lf 25632647 25632647) (.lf 27797637 28735544)) (.spT (.lf 25621270 25621270) (.lf 27797637 28721958)))) (.spT (.spC (.spT (.spC (.spT (.lf 13434873 13434873) (.lf 14528191 14994773)) (.spT (.lf 13422949 13422949) (.lf 14514044 14980626))) (.lf 20196283 20196283)) (.spT (.spC (.spT (.lf 13411083 13411083) (.lf 14499908 14965248)) (.spT (.lf 13399273 13399273) (.lf 14492839 14958178))) (.lf 20179739 20179739))) (.spC (.spT (.lf 25610186 25610186) (.lf 27800787 28713867)) (.spT (.lf 25599394 25599394) (.lf 27800787 28713867)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩) (by decide +kernel) c4_B1a_sub_134_p0 c4_B1a_sub_134_p1) c4_B1a_sub_134_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩) (by decide +kernel) c4_B1a_sub_134_p3 c4_B1a_sub_134_p4) c4_B1a_sub_134_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩) (by decide +kernel) c4_B1a_sub_134_p6 c4_B1a_sub_134_p7) c4_B1a_sub_134_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩) (by decide +kernel) c4_B1a_sub_134_p9 c4_B1a_sub_134_p10) c4_B1a_sub_134_p11)))

private theorem c4_B1a_sub_135_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39786293 39786293) (.lf 50024001 50024001)) (.spT (.lf 39759099 39759099) (.lf 50004077 50004077))) (.spT (.lf 39719606 39719606) (.lf 49975655 49975655))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 39669323 39669323) (.lf 49940437 49940437)) (.spT (.lf 39621691 39621691) (.lf 49908207 49908207))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39576640 39576640) (.lf 49878891 49878891)) (.spT (.lf 39534105 39534105) (.lf 49852416 49852416))) (.spC (.spT (.lf 39494023 39494023) (.lf 49828712 49828712)) (.spT (.lf 39456334 39456334) (.lf 49807714 49807714)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39420980 39420980) (.lf 49789356 49789356)) (.spT (.lf 39387904 39387904) (.lf 49773578 49773578))) (.spC (.spT (.lf 39357053 39357053) (.lf 49760321 49760321)) (.spT (.lf 39328376 39328376) (.lf 49749527 49749527)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39301823 39301823) (.lf 49741143 49741143)) (.spT (.lf 39277347 39277347) (.lf 49735115 49735115))) (.spC (.spT (.lf 39254900 39254900) (.lf 49731394 49731394)) (.spT (.lf 39234439 39234439) (.lf 49729930 49729930)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39215922 39215922) (.lf 49730678 49730678)) (.spT (.lf 39199307 39199307) (.lf 49733591 49733591))) (.spC (.spT (.lf 39184554 39184554) (.lf 49738628 49738628)) (.spT (.lf 39171627 39171627) (.lf 49745745 49745745)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39160487 39160487) (.lf 49754903 49754903)) (.spT (.lf 39151101 39151101) (.lf 49766064 49766064))) (.spC (.spT (.lf 39143432 39143432) (.lf 49779190 49779190)) (.spT (.lf 39137450 39137450) (.lf 49794245 49794245)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39133121 39133121) (.lf 49811195 49811195)) (.spT (.lf 39130416 39130416) (.lf 49830006 49830006))) (.spC (.spT (.lf 39129304 39129304) (.lf 49850647 49850647)) (.spT (.lf 39129758 39129758) (.lf 49873085 49873085)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_135_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39131750 39131750) (.lf 49897293 49897293)) (.spT (.lf 39135253 39135253) (.lf 49923240 49923240))) (.spC (.spT (.lf 39140242 39140242) (.lf 49950899 49950899)) (.spT (.lf 39146692 39146692) (.lf 49980243 49980243)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_135 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39786293 39786293) (.lf 50024001 50024001)) (.spT (.lf 39759099 39759099) (.lf 50004077 50004077))) (.spT (.lf 39719606 39719606) (.lf 49975655 49975655))) (.spC (.spT (.lf 39669323 39669323) (.lf 49940437 49940437)) (.spT (.lf 39621691 39621691) (.lf 49908207 49908207)))) (.spC (.spC (.spT (.lf 39576640 39576640) (.lf 49878891 49878891)) (.spT (.lf 39534105 39534105) (.lf 49852416 49852416))) (.spC (.spT (.lf 39494023 39494023) (.lf 49828712 49828712)) (.spT (.lf 39456334 39456334) (.lf 49807714 49807714))))) (.spC (.spC (.spC (.spT (.lf 39420980 39420980) (.lf 49789356 49789356)) (.spT (.lf 39387904 39387904) (.lf 49773578 49773578))) (.spC (.spT (.lf 39357053 39357053) (.lf 49760321 49760321)) (.spT (.lf 39328376 39328376) (.lf 49749527 49749527)))) (.spC (.spC (.spT (.lf 39301823 39301823) (.lf 49741143 49741143)) (.spT (.lf 39277347 39277347) (.lf 49735115 49735115))) (.spC (.spT (.lf 39254900 39254900) (.lf 49731394 49731394)) (.spT (.lf 39234439 39234439) (.lf 49729930 49729930)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39215922 39215922) (.lf 49730678 49730678)) (.spT (.lf 39199307 39199307) (.lf 49733591 49733591))) (.spC (.spT (.lf 39184554 39184554) (.lf 49738628 49738628)) (.spT (.lf 39171627 39171627) (.lf 49745745 49745745)))) (.spC (.spC (.spT (.lf 39160487 39160487) (.lf 49754903 49754903)) (.spT (.lf 39151101 39151101) (.lf 49766064 49766064))) (.spC (.spT (.lf 39143432 39143432) (.lf 49779190 49779190)) (.spT (.lf 39137450 39137450) (.lf 49794245 49794245))))) (.spC (.spC (.spC (.spT (.lf 39133121 39133121) (.lf 49811195 49811195)) (.spT (.lf 39130416 39130416) (.lf 49830006 49830006))) (.spC (.spT (.lf 39129304 39129304) (.lf 49850647 49850647)) (.spT (.lf 39129758 39129758) (.lf 49873085 49873085)))) (.spC (.spC (.spT (.lf 39131750 39131750) (.lf 49897293 49897293)) (.spT (.lf 39135253 39135253) (.lf 49923240 49923240))) (.spC (.spT (.lf 39140242 39140242) (.lf 49950899 49950899)) (.spT (.lf 39146692 39146692) (.lf 49980243 49980243))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B1a_sub_135_p0 c4_B1a_sub_135_p1) c4_B1a_sub_135_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B1a_sub_135_p3 c4_B1a_sub_135_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B1a_sub_135_p5 c4_B1a_sub_135_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B1a_sub_135_p7 c4_B1a_sub_135_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13582510 13582510) (.lf 14648949 15138168)) (.spT (.lf 13569879 13569879) (.lf 14641796 15123862))) (.lf 20301166 20301166)) (.spT (.spC (.spT (.lf 13557308 13557308) (.lf 14627512 15115538)) (.spT (.lf 13544798 13544798) (.lf 14620366 15101246))) (.lf 20283003 20283003))) (.spC (.spT (.lf 25681150 25681150) (.lf 27835165 28784427)) (.spT (.lf 25668570 25668570) (.lf 27821574 28770835)))) (.spT (.spC (.spT (.spC (.spT (.lf 13532348 13532348) (.lf 14606095 15091803)) (.spT (.lf 13519958 13519958) (.lf 14598956 15077525))) (.lf 20265117 20265117)) (.spT (.spC (.spT (.lf 13507627 13507627) (.lf 14586671 15058200)) (.spT (.lf 13495355 13495355) (.lf 14572440 15051085))) (.lf 20247504 20247504))) (.spC (.spT (.lf 25656294 25656294) (.lf 27821574 28759645)) (.spT (.lf 25644321 25644321) (.lf 27807996 28746066))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13483142 13483142) (.lf 14567147 15033897)) (.spT (.lf 13470988 13470988) (.lf 14552963 15026805))) (.lf 20230163 20230163)) (.spT (.spC (.spT (.lf 13458892 13458892) (.lf 14545822 15018423)) (.spT (.lf 13446853 13446853) (.lf 14538737 15004253))) (.lf 20213090 20213090))) (.spC (.spT (.lf 25632647 25632647) (.lf 27797637 28735544)) (.spT (.lf 25621270 25621270) (.lf 27797637 28721958)))) (.spT (.spC (.spT (.spC (.spT (.lf 13434873 13434873) (.lf 14528191 14994773)) (.spT (.lf 13422949 13422949) (.lf 14514044 14980626))) (.lf 20196283 20196283)) (.spT (.spC (.spT (.lf 13411083 13411083) (.lf 14499908 14965248)) (.spT (.lf 13399273 13399273) (.lf 14492839 14958178))) (.lf 20179739 20179739))) (.spC (.spT (.lf 25610186 25610186) (.lf 27800787 28713867)) (.spT (.lf 25599394 25599394) (.lf 27800787 28713867)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39786293 39786293) (.lf 50024001 50024001)) (.spT (.lf 39759099 39759099) (.lf 50004077 50004077))) (.spT (.lf 39719606 39719606) (.lf 49975655 49975655))) (.spC (.spT (.lf 39669323 39669323) (.lf 49940437 49940437)) (.spT (.lf 39621691 39621691) (.lf 49908207 49908207)))) (.spC (.spC (.spT (.lf 39576640 39576640) (.lf 49878891 49878891)) (.spT (.lf 39534105 39534105) (.lf 49852416 49852416))) (.spC (.spT (.lf 39494023 39494023) (.lf 49828712 49828712)) (.spT (.lf 39456334 39456334) (.lf 49807714 49807714))))) (.spC (.spC (.spC (.spT (.lf 39420980 39420980) (.lf 49789356 49789356)) (.spT (.lf 39387904 39387904) (.lf 49773578 49773578))) (.spC (.spT (.lf 39357053 39357053) (.lf 49760321 49760321)) (.spT (.lf 39328376 39328376) (.lf 49749527 49749527)))) (.spC (.spC (.spT (.lf 39301823 39301823) (.lf 49741143 49741143)) (.spT (.lf 39277347 39277347) (.lf 49735115 49735115))) (.spC (.spT (.lf 39254900 39254900) (.lf 49731394 49731394)) (.spT (.lf 39234439 39234439) (.lf 49729930 49729930)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39215922 39215922) (.lf 49730678 49730678)) (.spT (.lf 39199307 39199307) (.lf 49733591 49733591))) (.spC (.spT (.lf 39184554 39184554) (.lf 49738628 49738628)) (.spT (.lf 39171627 39171627) (.lf 49745745 49745745)))) (.spC (.spC (.spT (.lf 39160487 39160487) (.lf 49754903 49754903)) (.spT (.lf 39151101 39151101) (.lf 49766064 49766064))) (.spC (.spT (.lf 39143432 39143432) (.lf 49779190 49779190)) (.spT (.lf 39137450 39137450) (.lf 49794245 49794245))))) (.spC (.spC (.spC (.spT (.lf 39133121 39133121) (.lf 49811195 49811195)) (.spT (.lf 39130416 39130416) (.lf 49830006 49830006))) (.spC (.spT (.lf 39129304 39129304) (.lf 49850647 49850647)) (.spT (.lf 39129758 39129758) (.lf 49873085 49873085)))) (.spC (.spC (.spT (.lf 39131750 39131750) (.lf 49897293 49897293)) (.spT (.lf 39135253 39135253) (.lf 49923240 49923240))) (.spC (.spT (.lf 39140242 39140242) (.lf 49950899 49950899)) (.spT (.lf 39146692 39146692) (.lf 49980243 49980243))))))) = true) :=
  ⟨c4_B1a_sub_134, c4_B1a_sub_135⟩
