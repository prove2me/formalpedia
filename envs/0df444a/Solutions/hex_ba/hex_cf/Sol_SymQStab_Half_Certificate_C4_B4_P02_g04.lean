-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:45.664798+00:00
-- url     : https://prove2.me/submissions/b4213922-588e-49b2-939c-96b794321132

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_57_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 11352780 14021553) (.spT (.lf 11604701 11604701) (.lf 11341694 14010466))) (.lf 13773989 17034613)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11588092 11588092) (.lf 11325009 13990089)) (.spT (.lf 11571555 11571555) (.lf 11313944 13973492))) (.lf 13747008 16980650)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23484585 29063618) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11555091 11555091) (.lf 11298575 13954277)) (.spT (.lf 11538698 11538698) (.lf 11282009 13932188))) (.lf 13721624 16944838)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11522377 11522377) (.lf 11271018 13914440)) (.spT (.lf 11506127 11506127) (.lf 11254483 13897905))) (.lf 13694850 16904677)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23427305 28958103) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11489947 11489947) (.lf 11243536 13872676)) (.spT (.lf 11473837 11473837) (.lf 11232534 13856173))) (.lf 13668142 16868082)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11457797 11457797) (.lf 11221586 13833009)) (.spT (.lf 11441827 11441827) (.lf 11210606 13822029))) (.lf 13641459 16828059)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23347382 28847034) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p9 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11425925 11425925) (.lf 11194214 13800560)) (.spT (.lf 11410091 11410091) (.lf 11183261 13784130))) (.lf 13608184 16782827)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p10 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11394325 11394325) (.lf 11162931 13758113)) (.spT (.lf 11378627 11378627) (.lf 11152041 13736331))) (.lf 13594869 16742881)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p11 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23301826 28745063) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p12 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11362996 11362996) (.lf 11141159 13719924)) (.spT (.lf 11347431 11347431) (.lf 11130290 13703620))) (.lf 13568354 16708395)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p13 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11331933 11331933) (.lf 11119357 13685944)) (.spT (.lf 11316500 11316500) (.lf 11103085 13669671))) (.lf 13541801 16668566)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p14 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23233623 28655532) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p15 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11301133 11301133) (.lf 11093055 13654017)) (.spT (.lf 11285831 11285831) (.lf 11082233 13632372))) (.lf 13509769 16629584)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p16 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11270594 11270594) (.lf 11066031 13614642)) (.spT (.lf 11255421 11255421) (.lf 11055224 13598432))) (.lf 13490018 16596665)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p17 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23165688 28548337) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p18 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11240312 11240312) (.lf 11044412 13577760)) (.spT (.lf 11225266 11225266) (.lf 11033626 13561581))) (.lf 13463664 16559350)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p19 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11210283 11210283) (.lf 11017487 13537349)) (.spT (.lf 11195363 11195363) (.lf 11006718 13526580))) (.lf 13443971 16519964)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p20 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23169396 28495036) (.lf 23169396 28495036)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p21 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11180505 11180505) (.lf 10996000 13509608)) (.spT (.lf 11165709 11165709) (.lf 10985252 13488111))) (.lf 13417751 16481031)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p22 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11150975 11150975) (.lf 10974545 13470771)) (.spT (.lf 11136302 11136302) (.lf 10963817 13454679))) (.lf 13391570 16441760)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_57_p23 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23101650 28424014) (.lf 23101650 28424014)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_57 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11352780 14021553) (.spT (.lf 11604701 11604701) (.lf 11341694 14010466))) (.lf 13773989 17034613)) (.spT (.spC (.spT (.lf 11588092 11588092) (.lf 11325009 13990089)) (.spT (.lf 11571555 11571555) (.lf 11313944 13973492))) (.lf 13747008 16980650))) (.lf 23484585 29063618)) (.spT (.spC (.spT (.spC (.spT (.lf 11555091 11555091) (.lf 11298575 13954277)) (.spT (.lf 11538698 11538698) (.lf 11282009 13932188))) (.lf 13721624 16944838)) (.spT (.spC (.spT (.lf 11522377 11522377) (.lf 11271018 13914440)) (.spT (.lf 11506127 11506127) (.lf 11254483 13897905))) (.lf 13694850 16904677))) (.lf 23427305 28958103))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11489947 11489947) (.lf 11243536 13872676)) (.spT (.lf 11473837 11473837) (.lf 11232534 13856173))) (.lf 13668142 16868082)) (.spT (.spC (.spT (.lf 11457797 11457797) (.lf 11221586 13833009)) (.spT (.lf 11441827 11441827) (.lf 11210606 13822029))) (.lf 13641459 16828059))) (.lf 23347382 28847034)) (.spT (.spC (.spT (.spC (.spT (.lf 11425925 11425925) (.lf 11194214 13800560)) (.spT (.lf 11410091 11410091) (.lf 11183261 13784130))) (.lf 13608184 16782827)) (.spT (.spC (.spT (.lf 11394325 11394325) (.lf 11162931 13758113)) (.spT (.lf 11378627 11378627) (.lf 11152041 13736331))) (.lf 13594869 16742881))) (.lf 23301826 28745063)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11362996 11362996) (.lf 11141159 13719924)) (.spT (.lf 11347431 11347431) (.lf 11130290 13703620))) (.lf 13568354 16708395)) (.spT (.spC (.spT (.lf 11331933 11331933) (.lf 11119357 13685944)) (.spT (.lf 11316500 11316500) (.lf 11103085 13669671))) (.lf 13541801 16668566))) (.lf 23233623 28655532)) (.spT (.spC (.spT (.spC (.spT (.lf 11301133 11301133) (.lf 11093055 13654017)) (.spT (.lf 11285831 11285831) (.lf 11082233 13632372))) (.lf 13509769 16629584)) (.spT (.spC (.spT (.lf 11270594 11270594) (.lf 11066031 13614642)) (.spT (.lf 11255421 11255421) (.lf 11055224 13598432))) (.lf 13490018 16596665))) (.lf 23165688 28548337))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11240312 11240312) (.lf 11044412 13577760)) (.spT (.lf 11225266 11225266) (.lf 11033626 13561581))) (.lf 13463664 16559350)) (.spT (.spC (.spT (.lf 11210283 11210283) (.lf 11017487 13537349)) (.spT (.lf 11195363 11195363) (.lf 11006718 13526580))) (.lf 13443971 16519964))) (.spC (.lf 23169396 28495036) (.lf 23169396 28495036))) (.spT (.spC (.spT (.spC (.spT (.lf 11180505 11180505) (.lf 10996000 13509608)) (.spT (.lf 11165709 11165709) (.lf 10985252 13488111))) (.lf 13417751 16481031)) (.spT (.spC (.spT (.lf 11150975 11150975) (.lf 10974545 13470771)) (.spT (.lf 11136302 11136302) (.lf 10963817 13454679))) (.lf 13391570 16441760))) (.spC (.lf 23101650 28424014) (.lf 23101650 28424014)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p0 c4_B4_sub_57_p1) c4_B4_sub_57_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p3 c4_B4_sub_57_p4) c4_B4_sub_57_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p6 c4_B4_sub_57_p7) c4_B4_sub_57_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p9 c4_B4_sub_57_p10) c4_B4_sub_57_p11))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p12 c4_B4_sub_57_p13) c4_B4_sub_57_p14) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p15 c4_B4_sub_57_p16) c4_B4_sub_57_p17)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p18 c4_B4_sub_57_p19) c4_B4_sub_57_p20) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B4_sub_57_p21 c4_B4_sub_57_p22) c4_B4_sub_57_p23))))

private theorem c4_B4_sub_58_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11121690 11121690) (.lf 10948010 13436481)) (.spT (.lf 11107138 11107138) (.lf 10931949 13415067))) (.lf 13365724 16412444)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11092646 11092646) (.lf 10926606 13403104)) (.spT (.lf 11078214 11078214) (.lf 10910577 13381732))) (.lf 13339594 16373248)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 23057063 28341827) (.lf 23057063 28341827)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11063842 11063842) (.lf 10901205 13368492)) (.spT (.lf 11049528 11049528) (.lf 10890580 13352554))) (.lf 13326643 16341065)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11035273 11035273) (.lf 10879893 13335222)) (.spT (.lf 11021077 11021077) (.lf 10869288 13319316))) (.lf 13300589 16301984)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22989645 28235567) (.lf 22989645 28235567)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11006938 11006938) (.lf 10858663 13301770)) (.spT (.lf 10992857 10992857) (.lf 10848080 13291186))) (.lf 13274637 16268034)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10978834 10978834) (.lf 10832158 13264145)) (.spT (.lf 10964867 10964867) (.lf 10821590 13253577))) (.lf 13255153 16235562)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22993084 28147195) (.lf 22959402 28147195)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p9 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10950957 10950957) (.lf 10811473 13236714)) (.spT (.lf 10937104 10937104) (.lf 10800925 13220892))) (.lf 13229841 16202457)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p10 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10923306 10923306) (.lf 10790398 13203811)) (.spT (.lf 10909564 10909564) (.lf 10779871 13188021))) (.lf 17844309 17844309)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_58_p11 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 22948219 28064921) (.spT (.lf 23386614 23386614) (.lf 22914604 28064921))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_58 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11121690 11121690) (.lf 10948010 13436481)) (.spT (.lf 11107138 11107138) (.lf 10931949 13415067))) (.lf 13365724 16412444)) (.spT (.spC (.spT (.lf 11092646 11092646) (.lf 10926606 13403104)) (.spT (.lf 11078214 11078214) (.lf 10910577 13381732))) (.lf 13339594 16373248))) (.spC (.lf 23057063 28341827) (.lf 23057063 28341827))) (.spT (.spC (.spT (.spC (.spT (.lf 11063842 11063842) (.lf 10901205 13368492)) (.spT (.lf 11049528 11049528) (.lf 10890580 13352554))) (.lf 13326643 16341065)) (.spT (.spC (.spT (.lf 11035273 11035273) (.lf 10879893 13335222)) (.spT (.lf 11021077 11021077) (.lf 10869288 13319316))) (.lf 13300589 16301984))) (.spC (.lf 22989645 28235567) (.lf 22989645 28235567)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11006938 11006938) (.lf 10858663 13301770)) (.spT (.lf 10992857 10992857) (.lf 10848080 13291186))) (.lf 13274637 16268034)) (.spT (.spC (.spT (.lf 10978834 10978834) (.lf 10832158 13264145)) (.spT (.lf 10964867 10964867) (.lf 10821590 13253577))) (.lf 13255153 16235562))) (.spC (.lf 22993084 28147195) (.lf 22959402 28147195))) (.spT (.spC (.spT (.spC (.spT (.lf 10950957 10950957) (.lf 10811473 13236714)) (.spT (.lf 10937104 10937104) (.lf 10800925 13220892))) (.lf 13229841 16202457)) (.spT (.spC (.spT (.lf 10923306 10923306) (.lf 10790398 13203811)) (.spT (.lf 10909564 10909564) (.lf 10779871 13188021))) (.lf 17844309 17844309))) (.spC (.lf 22948219 28064921) (.spT (.lf 23386614 23386614) (.lf 22914604 28064921)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216989652023223464659368542208, 0, true⟩) (by decide +kernel) c4_B4_sub_58_p0 c4_B4_sub_58_p1) c4_B4_sub_58_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217067023275678800926549737472, 0, true⟩) (by decide +kernel) c4_B4_sub_58_p3 c4_B4_sub_58_p4) c4_B4_sub_58_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) c4_B4_sub_58_p6 c4_B4_sub_58_p7) c4_B4_sub_58_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) c4_B4_sub_58_p9 c4_B4_sub_58_p10) c4_B4_sub_58_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11352780 14021553) (.spT (.lf 11604701 11604701) (.lf 11341694 14010466))) (.lf 13773989 17034613)) (.spT (.spC (.spT (.lf 11588092 11588092) (.lf 11325009 13990089)) (.spT (.lf 11571555 11571555) (.lf 11313944 13973492))) (.lf 13747008 16980650))) (.lf 23484585 29063618)) (.spT (.spC (.spT (.spC (.spT (.lf 11555091 11555091) (.lf 11298575 13954277)) (.spT (.lf 11538698 11538698) (.lf 11282009 13932188))) (.lf 13721624 16944838)) (.spT (.spC (.spT (.lf 11522377 11522377) (.lf 11271018 13914440)) (.spT (.lf 11506127 11506127) (.lf 11254483 13897905))) (.lf 13694850 16904677))) (.lf 23427305 28958103))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11489947 11489947) (.lf 11243536 13872676)) (.spT (.lf 11473837 11473837) (.lf 11232534 13856173))) (.lf 13668142 16868082)) (.spT (.spC (.spT (.lf 11457797 11457797) (.lf 11221586 13833009)) (.spT (.lf 11441827 11441827) (.lf 11210606 13822029))) (.lf 13641459 16828059))) (.lf 23347382 28847034)) (.spT (.spC (.spT (.spC (.spT (.lf 11425925 11425925) (.lf 11194214 13800560)) (.spT (.lf 11410091 11410091) (.lf 11183261 13784130))) (.lf 13608184 16782827)) (.spT (.spC (.spT (.lf 11394325 11394325) (.lf 11162931 13758113)) (.spT (.lf 11378627 11378627) (.lf 11152041 13736331))) (.lf 13594869 16742881))) (.lf 23301826 28745063)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11362996 11362996) (.lf 11141159 13719924)) (.spT (.lf 11347431 11347431) (.lf 11130290 13703620))) (.lf 13568354 16708395)) (.spT (.spC (.spT (.lf 11331933 11331933) (.lf 11119357 13685944)) (.spT (.lf 11316500 11316500) (.lf 11103085 13669671))) (.lf 13541801 16668566))) (.lf 23233623 28655532)) (.spT (.spC (.spT (.spC (.spT (.lf 11301133 11301133) (.lf 11093055 13654017)) (.spT (.lf 11285831 11285831) (.lf 11082233 13632372))) (.lf 13509769 16629584)) (.spT (.spC (.spT (.lf 11270594 11270594) (.lf 11066031 13614642)) (.spT (.lf 11255421 11255421) (.lf 11055224 13598432))) (.lf 13490018 16596665))) (.lf 23165688 28548337))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11240312 11240312) (.lf 11044412 13577760)) (.spT (.lf 11225266 11225266) (.lf 11033626 13561581))) (.lf 13463664 16559350)) (.spT (.spC (.spT (.lf 11210283 11210283) (.lf 11017487 13537349)) (.spT (.lf 11195363 11195363) (.lf 11006718 13526580))) (.lf 13443971 16519964))) (.spC (.lf 23169396 28495036) (.lf 23169396 28495036))) (.spT (.spC (.spT (.spC (.spT (.lf 11180505 11180505) (.lf 10996000 13509608)) (.spT (.lf 11165709 11165709) (.lf 10985252 13488111))) (.lf 13417751 16481031)) (.spT (.spC (.spT (.lf 11150975 11150975) (.lf 10974545 13470771)) (.spT (.lf 11136302 11136302) (.lf 10963817 13454679))) (.lf 13391570 16441760))) (.spC (.lf 23101650 28424014) (.lf 23101650 28424014)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11121690 11121690) (.lf 10948010 13436481)) (.spT (.lf 11107138 11107138) (.lf 10931949 13415067))) (.lf 13365724 16412444)) (.spT (.spC (.spT (.lf 11092646 11092646) (.lf 10926606 13403104)) (.spT (.lf 11078214 11078214) (.lf 10910577 13381732))) (.lf 13339594 16373248))) (.spC (.lf 23057063 28341827) (.lf 23057063 28341827))) (.spT (.spC (.spT (.spC (.spT (.lf 11063842 11063842) (.lf 10901205 13368492)) (.spT (.lf 11049528 11049528) (.lf 10890580 13352554))) (.lf 13326643 16341065)) (.spT (.spC (.spT (.lf 11035273 11035273) (.lf 10879893 13335222)) (.spT (.lf 11021077 11021077) (.lf 10869288 13319316))) (.lf 13300589 16301984))) (.spC (.lf 22989645 28235567) (.lf 22989645 28235567)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11006938 11006938) (.lf 10858663 13301770)) (.spT (.lf 10992857 10992857) (.lf 10848080 13291186))) (.lf 13274637 16268034)) (.spT (.spC (.spT (.lf 10978834 10978834) (.lf 10832158 13264145)) (.spT (.lf 10964867 10964867) (.lf 10821590 13253577))) (.lf 13255153 16235562))) (.spC (.lf 22993084 28147195) (.lf 22959402 28147195))) (.spT (.spC (.spT (.spC (.spT (.lf 10950957 10950957) (.lf 10811473 13236714)) (.spT (.lf 10937104 10937104) (.lf 10800925 13220892))) (.lf 13229841 16202457)) (.spT (.spC (.spT (.lf 10923306 10923306) (.lf 10790398 13203811)) (.spT (.lf 10909564 10909564) (.lf 10779871 13188021))) (.lf 17844309 17844309))) (.spC (.lf 22948219 28064921) (.spT (.lf 23386614 23386614) (.lf 22914604 28064921)))))) = true) :=
  ⟨c4_B4_sub_57, c4_B4_sub_58⟩
