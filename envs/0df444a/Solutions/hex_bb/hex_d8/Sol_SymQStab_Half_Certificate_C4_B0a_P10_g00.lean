-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P10_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:14.568494+00:00
-- url     : https://prove2.me/submissions/6c591a46-1123-42e6-bca9-64d560ecf055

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

private theorem c4_B0a_sub_147_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36042630 36042630) (.lf 38325163 38664659)) (.spT (.lf 36002184 36002184) (.lf 38287755 38627250))) (.lf 48319823 48319823)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35962160 35962160) (.lf 38250382 38590006)) (.spT (.lf 35922553 35922553) (.lf 38213047 38552670))) (.lf 48237074 48237074)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35883358 35883358) (.lf 38175747 38515499)) (.spT (.lf 35844572 35844572) (.lf 38138485 38478236))) (.lf 48156288 48156288)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35806189 35806189) (.lf 38082663 38422542)) (.spT (.lf 35768205 35768205) (.lf 38045473 38385352))) (.lf 48077420 48077420)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35730616 35730616) (.lf 38008282 38348257)) (.spT (.lf 35693418 35693418) (.lf 37971146 38311121))) (.lf 48000431 48000431)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35656607 35656607) (.lf 37934119 38274221)) (.spT (.lf 35620178 35620178) (.lf 37897056 38237158))) (.lf 47925280 47925280)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35584127 35584127) (.lf 37860120 38209365)) (.spT (.lf 35548451 35548451) (.lf 37823111 38172356))) (.lf 47851928 47851928)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35513145 35513145) (.lf 37786246 38135601)) (.spT (.lf 35478206 35478206) (.lf 37749309 38098664))) (.lf 47780337 47780337)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35443630 35443630) (.lf 37730996 38080617)) (.spT (.lf 35409412 35409412) (.lf 37694114 38043734))) (.lf 47710472 47710472)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35375550 35375550) (.lf 37657375 38009475)) (.spT (.lf 35342040 35342040) (.lf 37620564 37972665))) (.lf 47642297 47642297)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35308877 35308877) (.lf 37583888 37936097)) (.spT (.lf 35276060 35276060) (.lf 37547131 37899340))) (.lf 47575777 47575777)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35243583 35243583) (.lf 37528861 37881177)) (.spT (.lf 35211443 35211443) (.lf 37492157 37844474))) (.lf 47510879 47510879)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p12 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35179638 35179638) (.lf 37455660 37808084)) (.spT (.lf 35148164 35148164) (.lf 37419010 37753110))) (.lf 47447570 47447570)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p13 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35117017 35117017) (.lf 37400846 37753379)) (.spT (.lf 35086194 35086194) (.lf 37364251 37698486))) (.lf 47385818 47385818)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p14 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35055693 35055693) (.lf 37327851 37680492)) (.spT (.lf 35025509 35025509) (.lf 37309580 37643949))) (.lf 47325594 47325594)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_147_p15 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34995640 34995640) (.lf 37273198 37625946)) (.spT (.lf 34966082 34966082) (.lf 37254954 37589458))) (.lf 47266867 47266867)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_147 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36042630 36042630) (.lf 38325163 38664659)) (.spT (.lf 36002184 36002184) (.lf 38287755 38627250))) (.lf 48319823 48319823)) (.spT (.spC (.spT (.lf 35962160 35962160) (.lf 38250382 38590006)) (.spT (.lf 35922553 35922553) (.lf 38213047 38552670))) (.lf 48237074 48237074))) (.spC (.spT (.spC (.spT (.lf 35883358 35883358) (.lf 38175747 38515499)) (.spT (.lf 35844572 35844572) (.lf 38138485 38478236))) (.lf 48156288 48156288)) (.spT (.spC (.spT (.lf 35806189 35806189) (.lf 38082663 38422542)) (.spT (.lf 35768205 35768205) (.lf 38045473 38385352))) (.lf 48077420 48077420)))) (.spC (.spC (.spT (.spC (.spT (.lf 35730616 35730616) (.lf 38008282 38348257)) (.spT (.lf 35693418 35693418) (.lf 37971146 38311121))) (.lf 48000431 48000431)) (.spT (.spC (.spT (.lf 35656607 35656607) (.lf 37934119 38274221)) (.spT (.lf 35620178 35620178) (.lf 37897056 38237158))) (.lf 47925280 47925280))) (.spC (.spT (.spC (.spT (.lf 35584127 35584127) (.lf 37860120 38209365)) (.spT (.lf 35548451 35548451) (.lf 37823111 38172356))) (.lf 47851928 47851928)) (.spT (.spC (.spT (.lf 35513145 35513145) (.lf 37786246 38135601)) (.spT (.lf 35478206 35478206) (.lf 37749309 38098664))) (.lf 47780337 47780337))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35443630 35443630) (.lf 37730996 38080617)) (.spT (.lf 35409412 35409412) (.lf 37694114 38043734))) (.lf 47710472 47710472)) (.spT (.spC (.spT (.lf 35375550 35375550) (.lf 37657375 38009475)) (.spT (.lf 35342040 35342040) (.lf 37620564 37972665))) (.lf 47642297 47642297))) (.spC (.spT (.spC (.spT (.lf 35308877 35308877) (.lf 37583888 37936097)) (.spT (.lf 35276060 35276060) (.lf 37547131 37899340))) (.lf 47575777 47575777)) (.spT (.spC (.spT (.lf 35243583 35243583) (.lf 37528861 37881177)) (.spT (.lf 35211443 35211443) (.lf 37492157 37844474))) (.lf 47510879 47510879)))) (.spC (.spC (.spT (.spC (.spT (.lf 35179638 35179638) (.lf 37455660 37808084)) (.spT (.lf 35148164 35148164) (.lf 37419010 37753110))) (.lf 47447570 47447570)) (.spT (.spC (.spT (.lf 35117017 35117017) (.lf 37400846 37753379)) (.spT (.lf 35086194 35086194) (.lf 37364251 37698486))) (.lf 47385818 47385818))) (.spC (.spT (.spC (.spT (.lf 35055693 35055693) (.lf 37327851 37680492)) (.spT (.lf 35025509 35025509) (.lf 37309580 37643949))) (.lf 47325594 47325594)) (.spT (.spC (.spT (.lf 34995640 34995640) (.lf 37273198 37625946)) (.spT (.lf 34966082 34966082) (.lf 37254954 37589458))) (.lf 47266867 47266867)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p0 c4_B0a_sub_147_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p2 c4_B0a_sub_147_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p4 c4_B0a_sub_147_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p6 c4_B0a_sub_147_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p8 c4_B0a_sub_147_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p10 c4_B0a_sub_147_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p12 c4_B0a_sub_147_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B0a_sub_147_p14 c4_B0a_sub_147_p15))))

private theorem c4_B0a_sub_148_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34936833 34936833) (.lf 37220299 37573151)) (.spT (.lf 34907890 34907890) (.lf 37202080 37536714))) (.lf 47209608 47209608)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34879249 34879249) (.lf 37165803 37518763)) (.spT (.lf 34850908 34850908) (.lf 37147612 37482379))) (.lf 47153788 47153788)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34822864 34822864) (.lf 37110712 37454856)) (.spT (.lf 34795114 34795114) (.lf 37074524 37418668))) (.lf 47099381 47099381)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34767655 34767655) (.lf 37038336 37400667)) (.spT (.lf 34740484 34740484) (.lf 37020268 37382600))) (.lf 47046360 47046360)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34713599 34713599) (.lf 36984071 37346496)) (.spT (.lf 34686997 34686997) (.lf 36966030 37328455))) (.lf 46994698 46994698)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34660676 34660676) (.lf 36947972 37310459)) (.spT (.lf 34634632 34634632) (.lf 36911925 37274412))) (.lf 46944370 46944370)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34608863 34608863) (.lf 36893910 37256490)) (.spT (.lf 34583367 34583367) (.lf 36857916 37220496))) (.lf 46895351 46895351)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34558141 34558141) (.lf 36839919 37202561)) (.spT (.lf 34533182 34533182) (.lf 36803960 37166603))) (.lf 46847619 46847619)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34508489 34508489) (.lf 36785996 37148700)) (.spT (.lf 34484058 34484058) (.lf 36768034 37130738))) (.lf 46801148 46801148)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34459887 34459887) (.lf 36732137 37094934)) (.spT (.lf 34435975 34435975) (.lf 36714201 37076998))) (.lf 46755917 46755917)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34412318 34412318) (.lf 36696274 37059133)) (.spT (.lf 34388915 34388915) (.lf 36660438 37023297))) (.lf 46711903 46711903)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34365762 34365762) (.lf 36642555 37005476)) (.spT (.lf 34342859 34342859) (.lf 36624654 36987575))) (.lf 46669085 46669085)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p12 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34320202 34320202) (.lf 36606928 36969910)) (.spT (.lf 34297789 34297789) (.lf 36571161 36934144))) (.lf 46627441 46627441)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p13 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34275619 34275619) (.lf 36553331 36916374)) (.spT (.lf 34253688 34253688) (.lf 36535465 36898509))) (.lf 46586952 46586952)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p14 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34231996 34231996) (.lf 36508095 36871161)) (.spT (.lf 34210540 34210540) (.lf 36490287 36853353))) (.lf 46547596 46547596)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_148_p15 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34189318 34189318) (.lf 36472460 36835588)) (.spT (.lf 34168327 34168327) (.lf 36454669 36817796))) (.lf 46509355 46509355)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_148 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34936833 34936833) (.lf 37220299 37573151)) (.spT (.lf 34907890 34907890) (.lf 37202080 37536714))) (.lf 47209608 47209608)) (.spT (.spC (.spT (.lf 34879249 34879249) (.lf 37165803 37518763)) (.spT (.lf 34850908 34850908) (.lf 37147612 37482379))) (.lf 47153788 47153788))) (.spC (.spT (.spC (.spT (.lf 34822864 34822864) (.lf 37110712 37454856)) (.spT (.lf 34795114 34795114) (.lf 37074524 37418668))) (.lf 47099381 47099381)) (.spT (.spC (.spT (.lf 34767655 34767655) (.lf 37038336 37400667)) (.spT (.lf 34740484 34740484) (.lf 37020268 37382600))) (.lf 47046360 47046360)))) (.spC (.spC (.spT (.spC (.spT (.lf 34713599 34713599) (.lf 36984071 37346496)) (.spT (.lf 34686997 34686997) (.lf 36966030 37328455))) (.lf 46994698 46994698)) (.spT (.spC (.spT (.lf 34660676 34660676) (.lf 36947972 37310459)) (.spT (.lf 34634632 34634632) (.lf 36911925 37274412))) (.lf 46944370 46944370))) (.spC (.spT (.spC (.spT (.lf 34608863 34608863) (.lf 36893910 37256490)) (.spT (.lf 34583367 34583367) (.lf 36857916 37220496))) (.lf 46895351 46895351)) (.spT (.spC (.spT (.lf 34558141 34558141) (.lf 36839919 37202561)) (.spT (.lf 34533182 34533182) (.lf 36803960 37166603))) (.lf 46847619 46847619))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34508489 34508489) (.lf 36785996 37148700)) (.spT (.lf 34484058 34484058) (.lf 36768034 37130738))) (.lf 46801148 46801148)) (.spT (.spC (.spT (.lf 34459887 34459887) (.lf 36732137 37094934)) (.spT (.lf 34435975 34435975) (.lf 36714201 37076998))) (.lf 46755917 46755917))) (.spC (.spT (.spC (.spT (.lf 34412318 34412318) (.lf 36696274 37059133)) (.spT (.lf 34388915 34388915) (.lf 36660438 37023297))) (.lf 46711903 46711903)) (.spT (.spC (.spT (.lf 34365762 34365762) (.lf 36642555 37005476)) (.spT (.lf 34342859 34342859) (.lf 36624654 36987575))) (.lf 46669085 46669085)))) (.spC (.spC (.spT (.spC (.spT (.lf 34320202 34320202) (.lf 36606928 36969910)) (.spT (.lf 34297789 34297789) (.lf 36571161 36934144))) (.lf 46627441 46627441)) (.spT (.spC (.spT (.lf 34275619 34275619) (.lf 36553331 36916374)) (.spT (.lf 34253688 34253688) (.lf 36535465 36898509))) (.lf 46586952 46586952))) (.spC (.spT (.spC (.spT (.lf 34231996 34231996) (.lf 36508095 36871161)) (.spT (.lf 34210540 34210540) (.lf 36490287 36853353))) (.lf 46547596 46547596)) (.spT (.spC (.spT (.lf 34189318 34189318) (.lf 36472460 36835588)) (.spT (.lf 34168327 34168327) (.lf 36454669 36817796))) (.lf 46509355 46509355)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p0 c4_B0a_sub_148_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p2 c4_B0a_sub_148_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p4 c4_B0a_sub_148_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p6 c4_B0a_sub_148_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p8 c4_B0a_sub_148_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p10 c4_B0a_sub_148_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p12 c4_B0a_sub_148_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B0a_sub_148_p14 c4_B0a_sub_148_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36042630 36042630) (.lf 38325163 38664659)) (.spT (.lf 36002184 36002184) (.lf 38287755 38627250))) (.lf 48319823 48319823)) (.spT (.spC (.spT (.lf 35962160 35962160) (.lf 38250382 38590006)) (.spT (.lf 35922553 35922553) (.lf 38213047 38552670))) (.lf 48237074 48237074))) (.spC (.spT (.spC (.spT (.lf 35883358 35883358) (.lf 38175747 38515499)) (.spT (.lf 35844572 35844572) (.lf 38138485 38478236))) (.lf 48156288 48156288)) (.spT (.spC (.spT (.lf 35806189 35806189) (.lf 38082663 38422542)) (.spT (.lf 35768205 35768205) (.lf 38045473 38385352))) (.lf 48077420 48077420)))) (.spC (.spC (.spT (.spC (.spT (.lf 35730616 35730616) (.lf 38008282 38348257)) (.spT (.lf 35693418 35693418) (.lf 37971146 38311121))) (.lf 48000431 48000431)) (.spT (.spC (.spT (.lf 35656607 35656607) (.lf 37934119 38274221)) (.spT (.lf 35620178 35620178) (.lf 37897056 38237158))) (.lf 47925280 47925280))) (.spC (.spT (.spC (.spT (.lf 35584127 35584127) (.lf 37860120 38209365)) (.spT (.lf 35548451 35548451) (.lf 37823111 38172356))) (.lf 47851928 47851928)) (.spT (.spC (.spT (.lf 35513145 35513145) (.lf 37786246 38135601)) (.spT (.lf 35478206 35478206) (.lf 37749309 38098664))) (.lf 47780337 47780337))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35443630 35443630) (.lf 37730996 38080617)) (.spT (.lf 35409412 35409412) (.lf 37694114 38043734))) (.lf 47710472 47710472)) (.spT (.spC (.spT (.lf 35375550 35375550) (.lf 37657375 38009475)) (.spT (.lf 35342040 35342040) (.lf 37620564 37972665))) (.lf 47642297 47642297))) (.spC (.spT (.spC (.spT (.lf 35308877 35308877) (.lf 37583888 37936097)) (.spT (.lf 35276060 35276060) (.lf 37547131 37899340))) (.lf 47575777 47575777)) (.spT (.spC (.spT (.lf 35243583 35243583) (.lf 37528861 37881177)) (.spT (.lf 35211443 35211443) (.lf 37492157 37844474))) (.lf 47510879 47510879)))) (.spC (.spC (.spT (.spC (.spT (.lf 35179638 35179638) (.lf 37455660 37808084)) (.spT (.lf 35148164 35148164) (.lf 37419010 37753110))) (.lf 47447570 47447570)) (.spT (.spC (.spT (.lf 35117017 35117017) (.lf 37400846 37753379)) (.spT (.lf 35086194 35086194) (.lf 37364251 37698486))) (.lf 47385818 47385818))) (.spC (.spT (.spC (.spT (.lf 35055693 35055693) (.lf 37327851 37680492)) (.spT (.lf 35025509 35025509) (.lf 37309580 37643949))) (.lf 47325594 47325594)) (.spT (.spC (.spT (.lf 34995640 34995640) (.lf 37273198 37625946)) (.spT (.lf 34966082 34966082) (.lf 37254954 37589458))) (.lf 47266867 47266867)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34936833 34936833) (.lf 37220299 37573151)) (.spT (.lf 34907890 34907890) (.lf 37202080 37536714))) (.lf 47209608 47209608)) (.spT (.spC (.spT (.lf 34879249 34879249) (.lf 37165803 37518763)) (.spT (.lf 34850908 34850908) (.lf 37147612 37482379))) (.lf 47153788 47153788))) (.spC (.spT (.spC (.spT (.lf 34822864 34822864) (.lf 37110712 37454856)) (.spT (.lf 34795114 34795114) (.lf 37074524 37418668))) (.lf 47099381 47099381)) (.spT (.spC (.spT (.lf 34767655 34767655) (.lf 37038336 37400667)) (.spT (.lf 34740484 34740484) (.lf 37020268 37382600))) (.lf 47046360 47046360)))) (.spC (.spC (.spT (.spC (.spT (.lf 34713599 34713599) (.lf 36984071 37346496)) (.spT (.lf 34686997 34686997) (.lf 36966030 37328455))) (.lf 46994698 46994698)) (.spT (.spC (.spT (.lf 34660676 34660676) (.lf 36947972 37310459)) (.spT (.lf 34634632 34634632) (.lf 36911925 37274412))) (.lf 46944370 46944370))) (.spC (.spT (.spC (.spT (.lf 34608863 34608863) (.lf 36893910 37256490)) (.spT (.lf 34583367 34583367) (.lf 36857916 37220496))) (.lf 46895351 46895351)) (.spT (.spC (.spT (.lf 34558141 34558141) (.lf 36839919 37202561)) (.spT (.lf 34533182 34533182) (.lf 36803960 37166603))) (.lf 46847619 46847619))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34508489 34508489) (.lf 36785996 37148700)) (.spT (.lf 34484058 34484058) (.lf 36768034 37130738))) (.lf 46801148 46801148)) (.spT (.spC (.spT (.lf 34459887 34459887) (.lf 36732137 37094934)) (.spT (.lf 34435975 34435975) (.lf 36714201 37076998))) (.lf 46755917 46755917))) (.spC (.spT (.spC (.spT (.lf 34412318 34412318) (.lf 36696274 37059133)) (.spT (.lf 34388915 34388915) (.lf 36660438 37023297))) (.lf 46711903 46711903)) (.spT (.spC (.spT (.lf 34365762 34365762) (.lf 36642555 37005476)) (.spT (.lf 34342859 34342859) (.lf 36624654 36987575))) (.lf 46669085 46669085)))) (.spC (.spC (.spT (.spC (.spT (.lf 34320202 34320202) (.lf 36606928 36969910)) (.spT (.lf 34297789 34297789) (.lf 36571161 36934144))) (.lf 46627441 46627441)) (.spT (.spC (.spT (.lf 34275619 34275619) (.lf 36553331 36916374)) (.spT (.lf 34253688 34253688) (.lf 36535465 36898509))) (.lf 46586952 46586952))) (.spC (.spT (.spC (.spT (.lf 34231996 34231996) (.lf 36508095 36871161)) (.spT (.lf 34210540 34210540) (.lf 36490287 36853353))) (.lf 46547596 46547596)) (.spT (.spC (.spT (.lf 34189318 34189318) (.lf 36472460 36835588)) (.spT (.lf 34168327 34168327) (.lf 36454669 36817796))) (.lf 46509355 46509355)))))) = true) :=
  ⟨c4_B0a_sub_147, c4_B0a_sub_148⟩
