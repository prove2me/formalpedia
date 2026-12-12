-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:17.625125+00:00
-- url     : https://prove2.me/submissions/2603138c-1e91-45a9-8aaf-5fd28399a9fb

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_106_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56174072 56174072) (.lf 60211356 62248154)) (.spT (.lf 56031255 56031255) (.lf 60064427 62101225))) (.lf 81588086 81588086)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55892462 55892462) (.lf 59918014 61957214)) (.spT (.lf 55757574 55757574) (.lf 59771944 61811144))) (.lf 81241428 81241428)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55626479 55626479) (.lf 59645184 61695861)) (.spT (.lf 55499068 55499068) (.lf 59499281 61549958))) (.lf 80915493 80915493)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55375236 55375236) (.lf 59383837 61441059)) (.spT (.lf 55254884 55254884) (.lf 59238574 61295796))) (.lf 80609109 80609109)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55137913 55137913) (.lf 59114796 61173011)) (.spT (.lf 55024232 55024232) (.lf 58999562 61057777))) (.lf 80321191 80321191)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54913750 54913750) (.lf 58884329 60944195)) (.spT (.lf 54806382 54806382) (.lf 58769544 60829411))) (.lf 80050738 80050738)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54702044 54702044) (.lf 58683651 60773651)) (.spT (.lf 54600657 54600657) (.lf 58540660 60630660))) (.lf 79796819 79796819)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54502142 54502142) (.lf 58426364 60522583)) (.spT (.lf 54406426 54406426) (.lf 58340862 60437081))) (.lf 79558573 79558573)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54313437 54313437) (.lf 58229027 60325998)) (.spT (.lf 54223105 54223105) (.lf 58143814 60240785))) (.lf 79335196 79335196)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 54135364 54135364) (.lf 58058600 60156794)) (.spT (.lf 54050149 54050149) (.lf 57973637 60071830))) (.lf 79125942 79125942)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53967398 53967398) (.lf 57888824 59988033)) (.spT (.lf 53887049 53887049) (.lf 57804067 59903276))) (.lf 78930117 78930117)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53809046 53809046) (.lf 57747701 59814945)) (.spT (.lf 53733332 53733332) (.lf 57663151 59702211))) (.lf 78747070 78747070)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p12 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53659852 53659852) (.lf 57607769 59642837)) (.spT (.lf 53588554 53588554) (.lf 57551512 59558451))) (.lf 78576196 78576196)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p13 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53519386 53519386) (.lf 57467290 59484962)) (.spT (.lf 53452299 53452299) (.lf 57383068 59400740))) (.lf 78416928 78416928)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p14 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53387247 53387247) (.lf 57355186 59331213)) (.spT (.lf 53324181 53324181) (.lf 57299175 59275202))) (.lf 78268736 78268736)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_106_p15 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53263059 53263059) (.lf 57232392 59186940)) (.spT (.lf 53203835 53203835) (.lf 57176719 59131267))) (.lf 78131122 78131122)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_106 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56174072 56174072) (.lf 60211356 62248154)) (.spT (.lf 56031255 56031255) (.lf 60064427 62101225))) (.lf 81588086 81588086)) (.spT (.spC (.spT (.lf 55892462 55892462) (.lf 59918014 61957214)) (.spT (.lf 55757574 55757574) (.lf 59771944 61811144))) (.lf 81241428 81241428))) (.spC (.spT (.spC (.spT (.lf 55626479 55626479) (.lf 59645184 61695861)) (.spT (.lf 55499068 55499068) (.lf 59499281 61549958))) (.lf 80915493 80915493)) (.spT (.spC (.spT (.lf 55375236 55375236) (.lf 59383837 61441059)) (.spT (.lf 55254884 55254884) (.lf 59238574 61295796))) (.lf 80609109 80609109)))) (.spC (.spC (.spT (.spC (.spT (.lf 55137913 55137913) (.lf 59114796 61173011)) (.spT (.lf 55024232 55024232) (.lf 58999562 61057777))) (.lf 80321191 80321191)) (.spT (.spC (.spT (.lf 54913750 54913750) (.lf 58884329 60944195)) (.spT (.lf 54806382 54806382) (.lf 58769544 60829411))) (.lf 80050738 80050738))) (.spC (.spT (.spC (.spT (.lf 54702044 54702044) (.lf 58683651 60773651)) (.spT (.lf 54600657 54600657) (.lf 58540660 60630660))) (.lf 79796819 79796819)) (.spT (.spC (.spT (.lf 54502142 54502142) (.lf 58426364 60522583)) (.spT (.lf 54406426 54406426) (.lf 58340862 60437081))) (.lf 79558573 79558573))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54313437 54313437) (.lf 58229027 60325998)) (.spT (.lf 54223105 54223105) (.lf 58143814 60240785))) (.lf 79335196 79335196)) (.spT (.spC (.spT (.lf 54135364 54135364) (.lf 58058600 60156794)) (.spT (.lf 54050149 54050149) (.lf 57973637 60071830))) (.lf 79125942 79125942))) (.spC (.spT (.spC (.spT (.lf 53967398 53967398) (.lf 57888824 59988033)) (.spT (.lf 53887049 53887049) (.lf 57804067 59903276))) (.lf 78930117 78930117)) (.spT (.spC (.spT (.lf 53809046 53809046) (.lf 57747701 59814945)) (.spT (.lf 53733332 53733332) (.lf 57663151 59702211))) (.lf 78747070 78747070)))) (.spC (.spC (.spT (.spC (.spT (.lf 53659852 53659852) (.lf 57607769 59642837)) (.spT (.lf 53588554 53588554) (.lf 57551512 59558451))) (.lf 78576196 78576196)) (.spT (.spC (.spT (.lf 53519386 53519386) (.lf 57467290 59484962)) (.spT (.lf 53452299 53452299) (.lf 57383068 59400740))) (.lf 78416928 78416928))) (.spC (.spT (.spC (.spT (.lf 53387247 53387247) (.lf 57355186 59331213)) (.spT (.lf 53324181 53324181) (.lf 57299175 59275202))) (.lf 78268736 78268736)) (.spT (.spC (.spT (.lf 53263059 53263059) (.lf 57232392 59186940)) (.spT (.lf 53203835 53203835) (.lf 57176719 59131267))) (.lf 78131122 78131122)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p0 c4_B0c_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p2 c4_B0c_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p4 c4_B0c_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p6 c4_B0c_sub_106_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p8 c4_B0c_sub_106_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p10 c4_B0c_sub_106_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p12 c4_B0c_sub_106_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) c4_B0c_sub_106_p14 c4_B0c_sub_106_p15))))

private theorem c4_B0c_sub_107_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113625890 113625890) (.lf 122040230 127178768)) (.spT (.lf 112475897 112475897) (.lf 120853068 125991606))) (.spC (.lf 163945951 172192892) (.lf 163945951 172192892))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111404543 111404543) (.lf 119911621 124798538)) (.spT (.lf 110405294 110405294) (.lf 118745166 123632083))) (.spC (.lf 161086429 169027533) (.lf 161086429 169027533))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109472323 109472323) (.lf 117889421 122455647)) (.spT (.lf 108600419 108600419) (.lf 116970205 121536432))) (.spC (.lf 158678566 166253327) (.lf 158678566 166253327))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107784909 107784909) (.lf 116206448 120603578)) (.spT (.lf 107021589 107021589) (.lf 115416696 119813826))) (.spC (.lf 156523862 163808607) (.lf 156523862 163808607))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106306664 106306664) (.lf 114606620 118935009)) (.spT (.lf 105636705 105636705) (.lf 113993453 118210356))) (.spC (.lf 154669309 161739613) (.lf 154669309 161739613))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105008600 105008600) (.lf 113271398 117427495)) (.spT (.lf 104419524 104419524) (.lf 112610281 116821471))) (.spC (.lf 153387293 159788497) (.lf 153387293 159788497))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103866901 103866901) (.lf 112062297 116264542)) (.spT (.lf 103348382 103348382) (.lf 111516184 115718429))) (.spC (.lf 151530380 158309672) (.lf 151530380 158309672))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102861817 102861817) (.lf 110973256 115185519)) (.spT (.lf 102405236 102405236) (.lf 110432450 114644713))) (.spC (.lf 150568182 156822047) (.lf 150568182 156822047))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101976832 101976832) (.lf 110011566 114252829)) (.spT (.lf 101574941 101574941) (.lf 109528353 113769616))) (.spC (.lf 149481904 155750041) (.lf 149481904 155750041))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101198032 101198032) (.lf 109156277 113415178)) (.spT (.lf 100844691 100844691) (.lf 108783366 113095540))) (.spC (.lf 148319752 154643041) (.lf 148319752 154643041))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100513611 100513611) (.lf 108412311 112730882)) (.spT (.lf 100203583 100203583) (.lf 108041761 112360332))) (.spC (.lf 147380791 153697746) (.lf 147380791 153697746))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99913486 99913486) (.lf 107726312 112060361)) (.spT (.lf 99642280 99642280) (.lf 107463180 111849855))) (.spC (.lf 146519755 152893139) (.lf 146519755 152893139))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p12 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99388998 99388998) (.lf 107153594 111554879)) (.spT (.lf 99152740 99152740) (.lf 106891733 111293018))) (.spC (.lf 145812028 152242797) (.lf 145812028 152242797))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p13 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98932669 98932669) (.lf 106683393 111098798)) (.spT (.lf 98728001 98728001) (.lf 106474824 110890228))) (.spC (.lf 145418244 151906370) (.lf 145418244 151906370))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p14 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98538006 98538006) (.lf 106268458 110674813)) (.spT (.lf 98362002 98362002) (.lf 106060699 110467054))) (.spC (.lf 144852653 151398345) (.lf 144852653 151398345))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_107_p15 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98199350 98199350) (.lf 105933464 110295248)) (.spT (.lf 98049450 98049450) (.lf 105778741 110088951))) (.spC (.lf 144499526 151164959) (.lf 144499526 151164959))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_107 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 113625890 113625890) (.lf 122040230 127178768)) (.spT (.lf 112475897 112475897) (.lf 120853068 125991606))) (.spC (.lf 163945951 172192892) (.lf 163945951 172192892))) (.spT (.spC (.spT (.lf 111404543 111404543) (.lf 119911621 124798538)) (.spT (.lf 110405294 110405294) (.lf 118745166 123632083))) (.spC (.lf 161086429 169027533) (.lf 161086429 169027533)))) (.spC (.spT (.spC (.spT (.lf 109472323 109472323) (.lf 117889421 122455647)) (.spT (.lf 108600419 108600419) (.lf 116970205 121536432))) (.spC (.lf 158678566 166253327) (.lf 158678566 166253327))) (.spT (.spC (.spT (.lf 107784909 107784909) (.lf 116206448 120603578)) (.spT (.lf 107021589 107021589) (.lf 115416696 119813826))) (.spC (.lf 156523862 163808607) (.lf 156523862 163808607))))) (.spC (.spC (.spT (.spC (.spT (.lf 106306664 106306664) (.lf 114606620 118935009)) (.spT (.lf 105636705 105636705) (.lf 113993453 118210356))) (.spC (.lf 154669309 161739613) (.lf 154669309 161739613))) (.spT (.spC (.spT (.lf 105008600 105008600) (.lf 113271398 117427495)) (.spT (.lf 104419524 104419524) (.lf 112610281 116821471))) (.spC (.lf 153387293 159788497) (.lf 153387293 159788497)))) (.spC (.spT (.spC (.spT (.lf 103866901 103866901) (.lf 112062297 116264542)) (.spT (.lf 103348382 103348382) (.lf 111516184 115718429))) (.spC (.lf 151530380 158309672) (.lf 151530380 158309672))) (.spT (.spC (.spT (.lf 102861817 102861817) (.lf 110973256 115185519)) (.spT (.lf 102405236 102405236) (.lf 110432450 114644713))) (.spC (.lf 150568182 156822047) (.lf 150568182 156822047)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101976832 101976832) (.lf 110011566 114252829)) (.spT (.lf 101574941 101574941) (.lf 109528353 113769616))) (.spC (.lf 149481904 155750041) (.lf 149481904 155750041))) (.spT (.spC (.spT (.lf 101198032 101198032) (.lf 109156277 113415178)) (.spT (.lf 100844691 100844691) (.lf 108783366 113095540))) (.spC (.lf 148319752 154643041) (.lf 148319752 154643041)))) (.spC (.spT (.spC (.spT (.lf 100513611 100513611) (.lf 108412311 112730882)) (.spT (.lf 100203583 100203583) (.lf 108041761 112360332))) (.spC (.lf 147380791 153697746) (.lf 147380791 153697746))) (.spT (.spC (.spT (.lf 99913486 99913486) (.lf 107726312 112060361)) (.spT (.lf 99642280 99642280) (.lf 107463180 111849855))) (.spC (.lf 146519755 152893139) (.lf 146519755 152893139))))) (.spC (.spC (.spT (.spC (.spT (.lf 99388998 99388998) (.lf 107153594 111554879)) (.spT (.lf 99152740 99152740) (.lf 106891733 111293018))) (.spC (.lf 145812028 152242797) (.lf 145812028 152242797))) (.spT (.spC (.spT (.lf 98932669 98932669) (.lf 106683393 111098798)) (.spT (.lf 98728001 98728001) (.lf 106474824 110890228))) (.spC (.lf 145418244 151906370) (.lf 145418244 151906370)))) (.spC (.spT (.spC (.spT (.lf 98538006 98538006) (.lf 106268458 110674813)) (.spT (.lf 98362002 98362002) (.lf 106060699 110467054))) (.spC (.lf 144852653 151398345) (.lf 144852653 151398345))) (.spT (.spC (.spT (.lf 98199350 98199350) (.lf 105933464 110295248)) (.spT (.lf 98049450 98049450) (.lf 105778741 110088951))) (.spC (.lf 144499526 151164959) (.lf 144499526 151164959))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p0 c4_B0c_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p2 c4_B0c_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p4 c4_B0c_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p6 c4_B0c_sub_107_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p8 c4_B0c_sub_107_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p10 c4_B0c_sub_107_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p12 c4_B0c_sub_107_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B0c_sub_107_p14 c4_B0c_sub_107_p15))))

private theorem c4_B0c_sub_108_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 212357383 212357383) (.lf 256498165 256498165)) (.spT (.lf 208685106 208685106) (.lf 252146803 252146803))) (.spC (.spT (.lf 300638947 300638947) (.lf 310613804 334656091)) (.spT (.lf 295608501 295608501) (.lf 305788735 328323188)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205503347 205503347) (.lf 248380817 248380817)) (.spT (.lf 202737771 202737771) (.lf 245111459 245111459))) (.spC (.spT (.lf 291258286 291258286) (.lf 301952457 323819043)) (.spT (.lf 287485148 287485148) (.lf 298141407 319128520)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200328438 200328438) (.lf 242267181 242267181)) (.spT (.lf 198226486 198226486) (.lf 239789658 239789658))) (.spC (.spT (.lf 284205924 284205924) (.lf 295283745 315214710)) (.spT (.lf 281352830 281352830) (.lf 292273571 311631169)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196391687 196391687) (.lf 237630873 237630873)) (.spT (.lf 194790618 194790618) (.lf 235750939 235750939))) (.spC (.spT (.lf 278870060 278870060) (.lf 290141225 308735476)) (.spT (.lf 276711260 276711260) (.lf 288024436 306054210)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193395287 193395287) (.lf 234116450 234116450)) (.spT (.lf 192182076 192182076) (.lf 232699221 232699221))) (.spC (.spT (.lf 274837613 274837613) (.lf 286089329 303746053)) (.spT (.lf 273216366 273216366) (.lf 284695132 301794177)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191130919 191130919) (.lf 231475310 231475310)) (.spT (.lf 190224661 190224661) (.lf 230424251 230424251))) (.spC (.spT (.lf 271819702 271819702) (.lf 283309868 300091844)) (.spT (.lf 270623841 270623841) (.lf 282344352 298712536)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189448555 189448555) (.lf 229528448 229528448)) (.spT (.lf 188789851 188789851) (.lf 228772694 228772694))) (.spC (.spT (.lf 269608342 269608342) (.lf 281106977 297569150)) (.spT (.lf 268755536 268755536) (.lf 280012644 296748400)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_108_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 188237476 188237476) (.lf 228143778 228143778)) (.spT (.lf 187781766 187781766) (.lf 227630176 227630176))) (.spC (.spT (.lf 268050080 268050080) (.lf 279318128 296260971)) (.spT (.lf 267478587 267478587) (.lf 278363894 295443055)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_108 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 212357383 212357383) (.lf 256498165 256498165)) (.spT (.lf 208685106 208685106) (.lf 252146803 252146803))) (.spC (.spT (.lf 300638947 300638947) (.lf 310613804 334656091)) (.spT (.lf 295608501 295608501) (.lf 305788735 328323188)))) (.spT (.spC (.spT (.lf 205503347 205503347) (.lf 248380817 248380817)) (.spT (.lf 202737771 202737771) (.lf 245111459 245111459))) (.spC (.spT (.lf 291258286 291258286) (.lf 301952457 323819043)) (.spT (.lf 287485148 287485148) (.lf 298141407 319128520))))) (.spC (.spT (.spC (.spT (.lf 200328438 200328438) (.lf 242267181 242267181)) (.spT (.lf 198226486 198226486) (.lf 239789658 239789658))) (.spC (.spT (.lf 284205924 284205924) (.lf 295283745 315214710)) (.spT (.lf 281352830 281352830) (.lf 292273571 311631169)))) (.spT (.spC (.spT (.lf 196391687 196391687) (.lf 237630873 237630873)) (.spT (.lf 194790618 194790618) (.lf 235750939 235750939))) (.spC (.spT (.lf 278870060 278870060) (.lf 290141225 308735476)) (.spT (.lf 276711260 276711260) (.lf 288024436 306054210)))))) (.spC (.spC (.spT (.spC (.spT (.lf 193395287 193395287) (.lf 234116450 234116450)) (.spT (.lf 192182076 192182076) (.lf 232699221 232699221))) (.spC (.spT (.lf 274837613 274837613) (.lf 286089329 303746053)) (.spT (.lf 273216366 273216366) (.lf 284695132 301794177)))) (.spT (.spC (.spT (.lf 191130919 191130919) (.lf 231475310 231475310)) (.spT (.lf 190224661 190224661) (.lf 230424251 230424251))) (.spC (.spT (.lf 271819702 271819702) (.lf 283309868 300091844)) (.spT (.lf 270623841 270623841) (.lf 282344352 298712536))))) (.spC (.spT (.spC (.spT (.lf 189448555 189448555) (.lf 229528448 229528448)) (.spT (.lf 188789851 188789851) (.lf 228772694 228772694))) (.spC (.spT (.lf 269608342 269608342) (.lf 281106977 297569150)) (.spT (.lf 268755536 268755536) (.lf 280012644 296748400)))) (.spT (.spC (.spT (.lf 188237476 188237476) (.lf 228143778 228143778)) (.spT (.lf 187781766 187781766) (.lf 227630176 227630176))) (.spC (.spT (.lf 268050080 268050080) (.lf 279318128 296260971)) (.spT (.lf 267478587 267478587) (.lf 278363894 295443055))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B0c_sub_108_p0 c4_B0c_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B0c_sub_108_p2 c4_B0c_sub_108_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B0c_sub_108_p4 c4_B0c_sub_108_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B0c_sub_108_p6 c4_B0c_sub_108_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56174072 56174072) (.lf 60211356 62248154)) (.spT (.lf 56031255 56031255) (.lf 60064427 62101225))) (.lf 81588086 81588086)) (.spT (.spC (.spT (.lf 55892462 55892462) (.lf 59918014 61957214)) (.spT (.lf 55757574 55757574) (.lf 59771944 61811144))) (.lf 81241428 81241428))) (.spC (.spT (.spC (.spT (.lf 55626479 55626479) (.lf 59645184 61695861)) (.spT (.lf 55499068 55499068) (.lf 59499281 61549958))) (.lf 80915493 80915493)) (.spT (.spC (.spT (.lf 55375236 55375236) (.lf 59383837 61441059)) (.spT (.lf 55254884 55254884) (.lf 59238574 61295796))) (.lf 80609109 80609109)))) (.spC (.spC (.spT (.spC (.spT (.lf 55137913 55137913) (.lf 59114796 61173011)) (.spT (.lf 55024232 55024232) (.lf 58999562 61057777))) (.lf 80321191 80321191)) (.spT (.spC (.spT (.lf 54913750 54913750) (.lf 58884329 60944195)) (.spT (.lf 54806382 54806382) (.lf 58769544 60829411))) (.lf 80050738 80050738))) (.spC (.spT (.spC (.spT (.lf 54702044 54702044) (.lf 58683651 60773651)) (.spT (.lf 54600657 54600657) (.lf 58540660 60630660))) (.lf 79796819 79796819)) (.spT (.spC (.spT (.lf 54502142 54502142) (.lf 58426364 60522583)) (.spT (.lf 54406426 54406426) (.lf 58340862 60437081))) (.lf 79558573 79558573))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 54313437 54313437) (.lf 58229027 60325998)) (.spT (.lf 54223105 54223105) (.lf 58143814 60240785))) (.lf 79335196 79335196)) (.spT (.spC (.spT (.lf 54135364 54135364) (.lf 58058600 60156794)) (.spT (.lf 54050149 54050149) (.lf 57973637 60071830))) (.lf 79125942 79125942))) (.spC (.spT (.spC (.spT (.lf 53967398 53967398) (.lf 57888824 59988033)) (.spT (.lf 53887049 53887049) (.lf 57804067 59903276))) (.lf 78930117 78930117)) (.spT (.spC (.spT (.lf 53809046 53809046) (.lf 57747701 59814945)) (.spT (.lf 53733332 53733332) (.lf 57663151 59702211))) (.lf 78747070 78747070)))) (.spC (.spC (.spT (.spC (.spT (.lf 53659852 53659852) (.lf 57607769 59642837)) (.spT (.lf 53588554 53588554) (.lf 57551512 59558451))) (.lf 78576196 78576196)) (.spT (.spC (.spT (.lf 53519386 53519386) (.lf 57467290 59484962)) (.spT (.lf 53452299 53452299) (.lf 57383068 59400740))) (.lf 78416928 78416928))) (.spC (.spT (.spC (.spT (.lf 53387247 53387247) (.lf 57355186 59331213)) (.spT (.lf 53324181 53324181) (.lf 57299175 59275202))) (.lf 78268736 78268736)) (.spT (.spC (.spT (.lf 53263059 53263059) (.lf 57232392 59186940)) (.spT (.lf 53203835 53203835) (.lf 57176719 59131267))) (.lf 78131122 78131122)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 113625890 113625890) (.lf 122040230 127178768)) (.spT (.lf 112475897 112475897) (.lf 120853068 125991606))) (.spC (.lf 163945951 172192892) (.lf 163945951 172192892))) (.spT (.spC (.spT (.lf 111404543 111404543) (.lf 119911621 124798538)) (.spT (.lf 110405294 110405294) (.lf 118745166 123632083))) (.spC (.lf 161086429 169027533) (.lf 161086429 169027533)))) (.spC (.spT (.spC (.spT (.lf 109472323 109472323) (.lf 117889421 122455647)) (.spT (.lf 108600419 108600419) (.lf 116970205 121536432))) (.spC (.lf 158678566 166253327) (.lf 158678566 166253327))) (.spT (.spC (.spT (.lf 107784909 107784909) (.lf 116206448 120603578)) (.spT (.lf 107021589 107021589) (.lf 115416696 119813826))) (.spC (.lf 156523862 163808607) (.lf 156523862 163808607))))) (.spC (.spC (.spT (.spC (.spT (.lf 106306664 106306664) (.lf 114606620 118935009)) (.spT (.lf 105636705 105636705) (.lf 113993453 118210356))) (.spC (.lf 154669309 161739613) (.lf 154669309 161739613))) (.spT (.spC (.spT (.lf 105008600 105008600) (.lf 113271398 117427495)) (.spT (.lf 104419524 104419524) (.lf 112610281 116821471))) (.spC (.lf 153387293 159788497) (.lf 153387293 159788497)))) (.spC (.spT (.spC (.spT (.lf 103866901 103866901) (.lf 112062297 116264542)) (.spT (.lf 103348382 103348382) (.lf 111516184 115718429))) (.spC (.lf 151530380 158309672) (.lf 151530380 158309672))) (.spT (.spC (.spT (.lf 102861817 102861817) (.lf 110973256 115185519)) (.spT (.lf 102405236 102405236) (.lf 110432450 114644713))) (.spC (.lf 150568182 156822047) (.lf 150568182 156822047)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101976832 101976832) (.lf 110011566 114252829)) (.spT (.lf 101574941 101574941) (.lf 109528353 113769616))) (.spC (.lf 149481904 155750041) (.lf 149481904 155750041))) (.spT (.spC (.spT (.lf 101198032 101198032) (.lf 109156277 113415178)) (.spT (.lf 100844691 100844691) (.lf 108783366 113095540))) (.spC (.lf 148319752 154643041) (.lf 148319752 154643041)))) (.spC (.spT (.spC (.spT (.lf 100513611 100513611) (.lf 108412311 112730882)) (.spT (.lf 100203583 100203583) (.lf 108041761 112360332))) (.spC (.lf 147380791 153697746) (.lf 147380791 153697746))) (.spT (.spC (.spT (.lf 99913486 99913486) (.lf 107726312 112060361)) (.spT (.lf 99642280 99642280) (.lf 107463180 111849855))) (.spC (.lf 146519755 152893139) (.lf 146519755 152893139))))) (.spC (.spC (.spT (.spC (.spT (.lf 99388998 99388998) (.lf 107153594 111554879)) (.spT (.lf 99152740 99152740) (.lf 106891733 111293018))) (.spC (.lf 145812028 152242797) (.lf 145812028 152242797))) (.spT (.spC (.spT (.lf 98932669 98932669) (.lf 106683393 111098798)) (.spT (.lf 98728001 98728001) (.lf 106474824 110890228))) (.spC (.lf 145418244 151906370) (.lf 145418244 151906370)))) (.spC (.spT (.spC (.spT (.lf 98538006 98538006) (.lf 106268458 110674813)) (.spT (.lf 98362002 98362002) (.lf 106060699 110467054))) (.spC (.lf 144852653 151398345) (.lf 144852653 151398345))) (.spT (.spC (.spT (.lf 98199350 98199350) (.lf 105933464 110295248)) (.spT (.lf 98049450 98049450) (.lf 105778741 110088951))) (.spC (.lf 144499526 151164959) (.lf 144499526 151164959))))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 212357383 212357383) (.lf 256498165 256498165)) (.spT (.lf 208685106 208685106) (.lf 252146803 252146803))) (.spC (.spT (.lf 300638947 300638947) (.lf 310613804 334656091)) (.spT (.lf 295608501 295608501) (.lf 305788735 328323188)))) (.spT (.spC (.spT (.lf 205503347 205503347) (.lf 248380817 248380817)) (.spT (.lf 202737771 202737771) (.lf 245111459 245111459))) (.spC (.spT (.lf 291258286 291258286) (.lf 301952457 323819043)) (.spT (.lf 287485148 287485148) (.lf 298141407 319128520))))) (.spC (.spT (.spC (.spT (.lf 200328438 200328438) (.lf 242267181 242267181)) (.spT (.lf 198226486 198226486) (.lf 239789658 239789658))) (.spC (.spT (.lf 284205924 284205924) (.lf 295283745 315214710)) (.spT (.lf 281352830 281352830) (.lf 292273571 311631169)))) (.spT (.spC (.spT (.lf 196391687 196391687) (.lf 237630873 237630873)) (.spT (.lf 194790618 194790618) (.lf 235750939 235750939))) (.spC (.spT (.lf 278870060 278870060) (.lf 290141225 308735476)) (.spT (.lf 276711260 276711260) (.lf 288024436 306054210)))))) (.spC (.spC (.spT (.spC (.spT (.lf 193395287 193395287) (.lf 234116450 234116450)) (.spT (.lf 192182076 192182076) (.lf 232699221 232699221))) (.spC (.spT (.lf 274837613 274837613) (.lf 286089329 303746053)) (.spT (.lf 273216366 273216366) (.lf 284695132 301794177)))) (.spT (.spC (.spT (.lf 191130919 191130919) (.lf 231475310 231475310)) (.spT (.lf 190224661 190224661) (.lf 230424251 230424251))) (.spC (.spT (.lf 271819702 271819702) (.lf 283309868 300091844)) (.spT (.lf 270623841 270623841) (.lf 282344352 298712536))))) (.spC (.spT (.spC (.spT (.lf 189448555 189448555) (.lf 229528448 229528448)) (.spT (.lf 188789851 188789851) (.lf 228772694 228772694))) (.spC (.spT (.lf 269608342 269608342) (.lf 281106977 297569150)) (.spT (.lf 268755536 268755536) (.lf 280012644 296748400)))) (.spT (.spC (.spT (.lf 188237476 188237476) (.lf 228143778 228143778)) (.spT (.lf 187781766 187781766) (.lf 227630176 227630176))) (.spC (.spT (.lf 268050080 268050080) (.lf 279318128 296260971)) (.spT (.lf 267478587 267478587) (.lf 278363894 295443055))))))) = true) :=
  ⟨c4_B0c_sub_106, c4_B0c_sub_107, c4_B0c_sub_108⟩
