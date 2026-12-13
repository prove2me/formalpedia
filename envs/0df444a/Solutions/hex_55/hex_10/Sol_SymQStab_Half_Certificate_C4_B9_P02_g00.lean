-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:31.670761+00:00
-- url     : https://prove2.me/submissions/266fe6a5-3450-4a43-9d17-6cdd1b0f1bb0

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_59_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14221174 21108690) (.lf 16362339 24272501)) (.spT (.lf 14193289 21050727) (.lf 16330256 24208335))) (.lf 20613654 30585307)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14178282 20992147) (.lf 16312990 24146417)) (.spT (.lf 14150725 20918919) (.lf 16281284 24098857))) (.lf 20573432 30464642)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14123100 20882625) (.lf 16249500 24024618)) (.spT (.lf 14093509 20806554) (.lf 16233693 23977197))) (.lf 20513295 30324375)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14068120 20759694) (.lf 16186241 23921070)) (.spT (.lf 14038617 20699671) (.lf 16170465 23857965))) (.lf 20473269 30224310)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p4 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14026757 20657396) (.lf 16138650 23809476)) (.spT (.lf 13981595 20597550) (.lf 16122921 23746558))) (.lf 20413074 30094184)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p5 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13961094 20553109) (.lf 16099280 23697500)) (.spT (.lf 13940674 20502762) (.lf 16075732 23642553))) (.lf 20373205 29984543)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p6 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13920345 20447658) (.lf 16052290 23582871)) (.spT (.lf 13868658 20366103) (.lf 16028788 23528032))) (.lf 20333568 29865517)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p7 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13879643 20325026) (.lf 16005354 23482332)) (.spT (.lf 13828106 20274969) (.lf 15981920 23427653))) (.lf 20274113 29746607)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p8 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13832643 20225003) (.lf 15951155 23371617)) (.spT (.lf 13756873 20150177) (.lf 15935563 23324840))) (.lf 20235087 29648304)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p9 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13728899 20096977) (.lf 15903159 23265184)) (.spT (.lf 13715531 20053606) (.lf 15887674 23218729))) (.lf 20195603 29529855)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p10 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13695440 20002952) (.lf 15864401 23163438)) (.spT (.lf 13675427 19961205) (.lf 15841219 23117073))) (.lf 20156197 29431340)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p11 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13662060 19920322) (.lf 15825734 23073105)) (.spT (.lf 13635428 19864769) (.lf 15794885 23011406))) (.lf 20116868 29313352)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p12 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13622112 19820435) (.lf 15779460 22963999)) (.spT (.lf 13595532 19780385) (.lf 15748670 22917816))) (.lf 20077615 29215162)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p13 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13582291 19731655) (.lf 15733332 22866030)) (.spT (.lf 13562404 19682495) (.lf 15710296 22812280))) (.lf 20028693 29117318)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p14 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13542528 19644501) (.lf 15687272 22769699)) (.spT (.lf 13516052 19604607) (.lf 15656603 22723696))) (.lf 19999340 29019493)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_59_p15 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13509497 19559108) (.lf 15649010 22676684)) (.spT (.lf 13459159 19487248) (.lf 15626053 22630770))) (.lf 19960317 28921935)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_59 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14221174 21108690) (.lf 16362339 24272501)) (.spT (.lf 14193289 21050727) (.lf 16330256 24208335))) (.lf 20613654 30585307)) (.spT (.spC (.spT (.lf 14178282 20992147) (.lf 16312990 24146417)) (.spT (.lf 14150725 20918919) (.lf 16281284 24098857))) (.lf 20573432 30464642))) (.spC (.spT (.spC (.spT (.lf 14123100 20882625) (.lf 16249500 24024618)) (.spT (.lf 14093509 20806554) (.lf 16233693 23977197))) (.lf 20513295 30324375)) (.spT (.spC (.spT (.lf 14068120 20759694) (.lf 16186241 23921070)) (.spT (.lf 14038617 20699671) (.lf 16170465 23857965))) (.lf 20473269 30224310)))) (.spC (.spC (.spT (.spC (.spT (.lf 14026757 20657396) (.lf 16138650 23809476)) (.spT (.lf 13981595 20597550) (.lf 16122921 23746558))) (.lf 20413074 30094184)) (.spT (.spC (.spT (.lf 13961094 20553109) (.lf 16099280 23697500)) (.spT (.lf 13940674 20502762) (.lf 16075732 23642553))) (.lf 20373205 29984543))) (.spC (.spT (.spC (.spT (.lf 13920345 20447658) (.lf 16052290 23582871)) (.spT (.lf 13868658 20366103) (.lf 16028788 23528032))) (.lf 20333568 29865517)) (.spT (.spC (.spT (.lf 13879643 20325026) (.lf 16005354 23482332)) (.spT (.lf 13828106 20274969) (.lf 15981920 23427653))) (.lf 20274113 29746607))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13832643 20225003) (.lf 15951155 23371617)) (.spT (.lf 13756873 20150177) (.lf 15935563 23324840))) (.lf 20235087 29648304)) (.spT (.spC (.spT (.lf 13728899 20096977) (.lf 15903159 23265184)) (.spT (.lf 13715531 20053606) (.lf 15887674 23218729))) (.lf 20195603 29529855))) (.spC (.spT (.spC (.spT (.lf 13695440 20002952) (.lf 15864401 23163438)) (.spT (.lf 13675427 19961205) (.lf 15841219 23117073))) (.lf 20156197 29431340)) (.spT (.spC (.spT (.lf 13662060 19920322) (.lf 15825734 23073105)) (.spT (.lf 13635428 19864769) (.lf 15794885 23011406))) (.lf 20116868 29313352)))) (.spC (.spC (.spT (.spC (.spT (.lf 13622112 19820435) (.lf 15779460 22963999)) (.spT (.lf 13595532 19780385) (.lf 15748670 22917816))) (.lf 20077615 29215162)) (.spT (.spC (.spT (.lf 13582291 19731655) (.lf 15733332 22866030)) (.spT (.lf 13562404 19682495) (.lf 15710296 22812280))) (.lf 20028693 29117318))) (.spC (.spT (.spC (.spT (.lf 13542528 19644501) (.lf 15687272 22769699)) (.spT (.lf 13516052 19604607) (.lf 15656603 22723696))) (.lf 19999340 29019493)) (.spT (.spC (.spT (.lf 13509497 19559108) (.lf 15649010 22676684)) (.spT (.lf 13459159 19487248) (.lf 15626053 22630770))) (.lf 19960317 28921935)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p0 c4_B9_sub_59_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p2 c4_B9_sub_59_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p4 c4_B9_sub_59_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p6 c4_B9_sub_59_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p8 c4_B9_sub_59_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p10 c4_B9_sub_59_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p12 c4_B9_sub_59_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B9_sub_59_p14 c4_B9_sub_59_p15))))

private theorem c4_B9_sub_60_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13470415 19468159) (.lf 15603739 22576717)) (.spT (.lf 13420213 19396487) (.lf 15580837 22530913))) (.lf 19912310 28806947)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13412278 19359518) (.lf 15571625 22492091)) (.spT (.lf 13386159 19312550) (.lf 15541300 22439023))) (.lf 19873457 28719527)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13373074 19274206) (.lf 15526108 22397622)) (.spT (.lf 13353522 19233375) (.lf 15503409 22352224))) (.lf 19834679 28612908)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13318866 19181760) (.lf 15480725 22311165)) (.spT (.lf 13290756 19139463) (.lf 15465607 22265811))) (.lf 19815328 28535505)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p4 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13271087 19107174) (.lf 15442720 22213815)) (.spT (.lf 13258127 19057440) (.lf 15427639 22176113))) (.lf 19766681 28437955)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p5 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13238725 19015428) (.lf 15405062 22129537)) (.spT (.lf 13219323 18974838) (.lf 15382485 22084383))) (.lf 19728112 28341532)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p6 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13206438 18922102) (.lf 15367492 22043623)) (.spT (.lf 13163531 18880046) (.lf 15352455 21998513))) (.lf 19708884 28264601)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p7 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13150714 18844190) (.lf 15337507 21959621)) (.spT (.lf 13131412 18803740) (.lf 15314996 21914599))) (.lf 19670427 28168460)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p8 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13095278 18724022) (.lf 15307722 21893199)) (.spT (.lf 13099491 18729990) (.lf 15277766 21833286))) (.lf 19632229 28091778)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p9 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13076474 18663168) (.lf 15250921 21790799)) (.spT (.lf 13046687 18648535) (.lf 15250921 21746378))) (.lf 19603499 27996011)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p10 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13021223 18565529) (.lf 15221156 21716784)) (.spT (.lf 13021223 18580654) (.lf 15221156 21672451))) (.lf 19565239 27909886)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p11 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12995878 18486521) (.lf 15191528 21631642)) (.spT (.lf 12983248 18504572) (.lf 15176765 21587352))) (.lf 19546132 27833459)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p12 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12964325 18410296) (.lf 15154645 21547781)) (.spT (.lf 12951714 18376493) (.lf 15139903 21510926))) (.lf 19517644 27747930)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p13 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12932760 18343482) (.lf 15117747 21473328)) (.spT (.lf 12920168 18309728) (.lf 15103027 21436527))) (.lf 19489081 27671763)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p14 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12901232 18269349) (.lf 15080893 21391565)) (.spT (.lf 12836064 18293005) (.lf 15073543 21354819))) (.lf 19460519 27595615)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_60_p15 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12823529 18146076) (.lf 15058823 21322547)) (.spT (.lf 12811030 18112479) (.lf 15044146 21285854))) (.lf 19432040 27510179)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_60 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13470415 19468159) (.lf 15603739 22576717)) (.spT (.lf 13420213 19396487) (.lf 15580837 22530913))) (.lf 19912310 28806947)) (.spT (.spC (.spT (.lf 13412278 19359518) (.lf 15571625 22492091)) (.spT (.lf 13386159 19312550) (.lf 15541300 22439023))) (.lf 19873457 28719527))) (.spC (.spT (.spC (.spT (.lf 13373074 19274206) (.lf 15526108 22397622)) (.spT (.lf 13353522 19233375) (.lf 15503409 22352224))) (.lf 19834679 28612908)) (.spT (.spC (.spT (.lf 13318866 19181760) (.lf 15480725 22311165)) (.spT (.lf 13290756 19139463) (.lf 15465607 22265811))) (.lf 19815328 28535505)))) (.spC (.spC (.spT (.spC (.spT (.lf 13271087 19107174) (.lf 15442720 22213815)) (.spT (.lf 13258127 19057440) (.lf 15427639 22176113))) (.lf 19766681 28437955)) (.spT (.spC (.spT (.lf 13238725 19015428) (.lf 15405062 22129537)) (.spT (.lf 13219323 18974838) (.lf 15382485 22084383))) (.lf 19728112 28341532))) (.spC (.spT (.spC (.spT (.lf 13206438 18922102) (.lf 15367492 22043623)) (.spT (.lf 13163531 18880046) (.lf 15352455 21998513))) (.lf 19708884 28264601)) (.spT (.spC (.spT (.lf 13150714 18844190) (.lf 15337507 21959621)) (.spT (.lf 13131412 18803740) (.lf 15314996 21914599))) (.lf 19670427 28168460))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13095278 18724022) (.lf 15307722 21893199)) (.spT (.lf 13099491 18729990) (.lf 15277766 21833286))) (.lf 19632229 28091778)) (.spT (.spC (.spT (.lf 13076474 18663168) (.lf 15250921 21790799)) (.spT (.lf 13046687 18648535) (.lf 15250921 21746378))) (.lf 19603499 27996011))) (.spC (.spT (.spC (.spT (.lf 13021223 18565529) (.lf 15221156 21716784)) (.spT (.lf 13021223 18580654) (.lf 15221156 21672451))) (.lf 19565239 27909886)) (.spT (.spC (.spT (.lf 12995878 18486521) (.lf 15191528 21631642)) (.spT (.lf 12983248 18504572) (.lf 15176765 21587352))) (.lf 19546132 27833459)))) (.spC (.spC (.spT (.spC (.spT (.lf 12964325 18410296) (.lf 15154645 21547781)) (.spT (.lf 12951714 18376493) (.lf 15139903 21510926))) (.lf 19517644 27747930)) (.spT (.spC (.spT (.lf 12932760 18343482) (.lf 15117747 21473328)) (.spT (.lf 12920168 18309728) (.lf 15103027 21436527))) (.lf 19489081 27671763))) (.spC (.spT (.spC (.spT (.lf 12901232 18269349) (.lf 15080893 21391565)) (.spT (.lf 12836064 18293005) (.lf 15073543 21354819))) (.lf 19460519 27595615)) (.spT (.spC (.spT (.lf 12823529 18146076) (.lf 15058823 21322547)) (.spT (.lf 12811030 18112479) (.lf 15044146 21285854))) (.lf 19432040 27510179)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p0 c4_B9_sub_60_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p2 c4_B9_sub_60_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p4 c4_B9_sub_60_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p6 c4_B9_sub_60_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p8 c4_B9_sub_60_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p10 c4_B9_sub_60_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p12 c4_B9_sub_60_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B9_sub_60_p14 c4_B9_sub_60_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14221174 21108690) (.lf 16362339 24272501)) (.spT (.lf 14193289 21050727) (.lf 16330256 24208335))) (.lf 20613654 30585307)) (.spT (.spC (.spT (.lf 14178282 20992147) (.lf 16312990 24146417)) (.spT (.lf 14150725 20918919) (.lf 16281284 24098857))) (.lf 20573432 30464642))) (.spC (.spT (.spC (.spT (.lf 14123100 20882625) (.lf 16249500 24024618)) (.spT (.lf 14093509 20806554) (.lf 16233693 23977197))) (.lf 20513295 30324375)) (.spT (.spC (.spT (.lf 14068120 20759694) (.lf 16186241 23921070)) (.spT (.lf 14038617 20699671) (.lf 16170465 23857965))) (.lf 20473269 30224310)))) (.spC (.spC (.spT (.spC (.spT (.lf 14026757 20657396) (.lf 16138650 23809476)) (.spT (.lf 13981595 20597550) (.lf 16122921 23746558))) (.lf 20413074 30094184)) (.spT (.spC (.spT (.lf 13961094 20553109) (.lf 16099280 23697500)) (.spT (.lf 13940674 20502762) (.lf 16075732 23642553))) (.lf 20373205 29984543))) (.spC (.spT (.spC (.spT (.lf 13920345 20447658) (.lf 16052290 23582871)) (.spT (.lf 13868658 20366103) (.lf 16028788 23528032))) (.lf 20333568 29865517)) (.spT (.spC (.spT (.lf 13879643 20325026) (.lf 16005354 23482332)) (.spT (.lf 13828106 20274969) (.lf 15981920 23427653))) (.lf 20274113 29746607))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13832643 20225003) (.lf 15951155 23371617)) (.spT (.lf 13756873 20150177) (.lf 15935563 23324840))) (.lf 20235087 29648304)) (.spT (.spC (.spT (.lf 13728899 20096977) (.lf 15903159 23265184)) (.spT (.lf 13715531 20053606) (.lf 15887674 23218729))) (.lf 20195603 29529855))) (.spC (.spT (.spC (.spT (.lf 13695440 20002952) (.lf 15864401 23163438)) (.spT (.lf 13675427 19961205) (.lf 15841219 23117073))) (.lf 20156197 29431340)) (.spT (.spC (.spT (.lf 13662060 19920322) (.lf 15825734 23073105)) (.spT (.lf 13635428 19864769) (.lf 15794885 23011406))) (.lf 20116868 29313352)))) (.spC (.spC (.spT (.spC (.spT (.lf 13622112 19820435) (.lf 15779460 22963999)) (.spT (.lf 13595532 19780385) (.lf 15748670 22917816))) (.lf 20077615 29215162)) (.spT (.spC (.spT (.lf 13582291 19731655) (.lf 15733332 22866030)) (.spT (.lf 13562404 19682495) (.lf 15710296 22812280))) (.lf 20028693 29117318))) (.spC (.spT (.spC (.spT (.lf 13542528 19644501) (.lf 15687272 22769699)) (.spT (.lf 13516052 19604607) (.lf 15656603 22723696))) (.lf 19999340 29019493)) (.spT (.spC (.spT (.lf 13509497 19559108) (.lf 15649010 22676684)) (.spT (.lf 13459159 19487248) (.lf 15626053 22630770))) (.lf 19960317 28921935)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13470415 19468159) (.lf 15603739 22576717)) (.spT (.lf 13420213 19396487) (.lf 15580837 22530913))) (.lf 19912310 28806947)) (.spT (.spC (.spT (.lf 13412278 19359518) (.lf 15571625 22492091)) (.spT (.lf 13386159 19312550) (.lf 15541300 22439023))) (.lf 19873457 28719527))) (.spC (.spT (.spC (.spT (.lf 13373074 19274206) (.lf 15526108 22397622)) (.spT (.lf 13353522 19233375) (.lf 15503409 22352224))) (.lf 19834679 28612908)) (.spT (.spC (.spT (.lf 13318866 19181760) (.lf 15480725 22311165)) (.spT (.lf 13290756 19139463) (.lf 15465607 22265811))) (.lf 19815328 28535505)))) (.spC (.spC (.spT (.spC (.spT (.lf 13271087 19107174) (.lf 15442720 22213815)) (.spT (.lf 13258127 19057440) (.lf 15427639 22176113))) (.lf 19766681 28437955)) (.spT (.spC (.spT (.lf 13238725 19015428) (.lf 15405062 22129537)) (.spT (.lf 13219323 18974838) (.lf 15382485 22084383))) (.lf 19728112 28341532))) (.spC (.spT (.spC (.spT (.lf 13206438 18922102) (.lf 15367492 22043623)) (.spT (.lf 13163531 18880046) (.lf 15352455 21998513))) (.lf 19708884 28264601)) (.spT (.spC (.spT (.lf 13150714 18844190) (.lf 15337507 21959621)) (.spT (.lf 13131412 18803740) (.lf 15314996 21914599))) (.lf 19670427 28168460))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13095278 18724022) (.lf 15307722 21893199)) (.spT (.lf 13099491 18729990) (.lf 15277766 21833286))) (.lf 19632229 28091778)) (.spT (.spC (.spT (.lf 13076474 18663168) (.lf 15250921 21790799)) (.spT (.lf 13046687 18648535) (.lf 15250921 21746378))) (.lf 19603499 27996011))) (.spC (.spT (.spC (.spT (.lf 13021223 18565529) (.lf 15221156 21716784)) (.spT (.lf 13021223 18580654) (.lf 15221156 21672451))) (.lf 19565239 27909886)) (.spT (.spC (.spT (.lf 12995878 18486521) (.lf 15191528 21631642)) (.spT (.lf 12983248 18504572) (.lf 15176765 21587352))) (.lf 19546132 27833459)))) (.spC (.spC (.spT (.spC (.spT (.lf 12964325 18410296) (.lf 15154645 21547781)) (.spT (.lf 12951714 18376493) (.lf 15139903 21510926))) (.lf 19517644 27747930)) (.spT (.spC (.spT (.lf 12932760 18343482) (.lf 15117747 21473328)) (.spT (.lf 12920168 18309728) (.lf 15103027 21436527))) (.lf 19489081 27671763))) (.spC (.spT (.spC (.spT (.lf 12901232 18269349) (.lf 15080893 21391565)) (.spT (.lf 12836064 18293005) (.lf 15073543 21354819))) (.lf 19460519 27595615)) (.spT (.spC (.spT (.lf 12823529 18146076) (.lf 15058823 21322547)) (.spT (.lf 12811030 18112479) (.lf 15044146 21285854))) (.lf 19432040 27510179)))))) = true) :=
  ⟨c4_B9_sub_59, c4_B9_sub_60⟩
