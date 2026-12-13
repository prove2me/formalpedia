-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:53.3554+00:00
-- url     : https://prove2.me/submissions/9ffd3ca4-8f1c-4425-8e67-d0bbea3caea2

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_42_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 17296323 17296323) (.lf 18151716 21403890)) (.spT (.lf 17249861 17249861) (.lf 18116298 21350763))) (.spT (.lf 17180833 17180833) (.lf 18054199 21288664))) (.lf 30080064 30080064)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17090012 17090012) (.lf 17973450 21168598)) (.spT (.lf 17000555 17000555) (.lf 17903650 21081348))) (.lf 27422339 32351771)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16912430 16912430) (.lf 17825178 20981638)) (.spT (.lf 16825609 16825609) (.lf 17755820 20886270))) (.lf 27249030 32128812)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16740063 16740063) (.lf 17686562 20795514)) (.spT (.lf 16655764 16655764) (.lf 17617609 20709322))) (.lf 27089834 31920659)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16572685 16572685) (.lf 17540306 20615714)) (.spT (.lf 16490800 16490800) (.lf 17480325 20530027))) (.lf 27018318 31822669)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16410084 16410084) (.lf 17410841 20444693)) (.spT (.lf 16330511 16330511) (.lf 17334478 20359844))) (.lf 26886650 31632576)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16252059 16252059) (.lf 17267142 20273715)) (.spT (.lf 16174702 16174702) (.lf 17208095 20197797))) (.lf 26815822 31524487)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16098420 16098420) (.lf 17139351 20107094)) (.spT (.lf 16023190 16023190) (.lf 17080883 20031921))) (.lf 26685268 31346900)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15948989 15948989) (.lf 17017481 19949373)) (.spT (.lf 15875799 15875799) (.lf 16951006 19874589))) (.lf 26547270 31172601)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15803597 15803597) (.lf 16893330 19797933)) (.spT (.lf 15732365 15732365) (.lf 16827212 19723550))) (.lf 26405168 30994145)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15662083 15662083) (.lf 16775889 19647141)) (.spT (.lf 15592733 15592733) (.lf 16710422 19573491))) (.lf 26360454 30924264)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15524296 15524296) (.lf 16658939 19502884)) (.spT (.lf 15456754 15456754) (.lf 16602221 19429960))) (.lf 26315925 30844146)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p12 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15390090 15390090) (.lf 16544930 19358283)) (.spT (.lf 15324288 15324288) (.lf 16488462 19285683))) (.lf 26199541 30681655)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p13 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15259331 15259331) (.lf 16432172 19217944)) (.spT (.lf 15195203 15195203) (.lf 16383984 19153693))) (.lf 26084574 30531784)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p14 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15131888 15131888) (.lf 16329637 19085265)) (.spT (.lf 15069371 15069371) (.lf 16274202 19013991))) (.lf 25983126 30468560)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_42_p15 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13761169 16111786) (.lf 16234374 18965484)) (.spT (.lf 13707727 16044060) (.lf 16171328 18886677))) (.lf 26021318 30399347)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_42 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17296323 17296323) (.lf 18151716 21403890)) (.spT (.lf 17249861 17249861) (.lf 18116298 21350763))) (.spT (.lf 17180833 17180833) (.lf 18054199 21288664))) (.lf 30080064 30080064)) (.spT (.spC (.spT (.lf 17090012 17090012) (.lf 17973450 21168598)) (.spT (.lf 17000555 17000555) (.lf 17903650 21081348))) (.lf 27422339 32351771))) (.spC (.spT (.spC (.spT (.lf 16912430 16912430) (.lf 17825178 20981638)) (.spT (.lf 16825609 16825609) (.lf 17755820 20886270))) (.lf 27249030 32128812)) (.spT (.spC (.spT (.lf 16740063 16740063) (.lf 17686562 20795514)) (.spT (.lf 16655764 16655764) (.lf 17617609 20709322))) (.lf 27089834 31920659)))) (.spC (.spC (.spT (.spC (.spT (.lf 16572685 16572685) (.lf 17540306 20615714)) (.spT (.lf 16490800 16490800) (.lf 17480325 20530027))) (.lf 27018318 31822669)) (.spT (.spC (.spT (.lf 16410084 16410084) (.lf 17410841 20444693)) (.spT (.lf 16330511 16330511) (.lf 17334478 20359844))) (.lf 26886650 31632576))) (.spC (.spT (.spC (.spT (.lf 16252059 16252059) (.lf 17267142 20273715)) (.spT (.lf 16174702 16174702) (.lf 17208095 20197797))) (.lf 26815822 31524487)) (.spT (.spC (.spT (.lf 16098420 16098420) (.lf 17139351 20107094)) (.spT (.lf 16023190 16023190) (.lf 17080883 20031921))) (.lf 26685268 31346900))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15948989 15948989) (.lf 17017481 19949373)) (.spT (.lf 15875799 15875799) (.lf 16951006 19874589))) (.lf 26547270 31172601)) (.spT (.spC (.spT (.lf 15803597 15803597) (.lf 16893330 19797933)) (.spT (.lf 15732365 15732365) (.lf 16827212 19723550))) (.lf 26405168 30994145))) (.spC (.spT (.spC (.spT (.lf 15662083 15662083) (.lf 16775889 19647141)) (.spT (.lf 15592733 15592733) (.lf 16710422 19573491))) (.lf 26360454 30924264)) (.spT (.spC (.spT (.lf 15524296 15524296) (.lf 16658939 19502884)) (.spT (.lf 15456754 15456754) (.lf 16602221 19429960))) (.lf 26315925 30844146)))) (.spC (.spC (.spT (.spC (.spT (.lf 15390090 15390090) (.lf 16544930 19358283)) (.spT (.lf 15324288 15324288) (.lf 16488462 19285683))) (.lf 26199541 30681655)) (.spT (.spC (.spT (.lf 15259331 15259331) (.lf 16432172 19217944)) (.spT (.lf 15195203 15195203) (.lf 16383984 19153693))) (.lf 26084574 30531784))) (.spC (.spT (.spC (.spT (.lf 15131888 15131888) (.lf 16329637 19085265)) (.spT (.lf 15069371 15069371) (.lf 16274202 19013991))) (.lf 25983126 30468560)) (.spT (.spC (.spT (.lf 13761169 16111786) (.lf 16234374 18965484)) (.spT (.lf 13707727 16044060) (.lf 16171328 18886677))) (.lf 26021318 30399347)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p0 c4_B2b_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p2 c4_B2b_sub_42_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p4 c4_B2b_sub_42_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p6 c4_B2b_sub_42_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p8 c4_B2b_sub_42_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p10 c4_B2b_sub_42_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p12 c4_B2b_sub_42_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B2b_sub_42_p14 c4_B2b_sub_42_p15))))

private theorem c4_B2b_sub_43_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13606579 15929805) (.lf 16126315 18827502)) (.spT (.lf 13623032 15869079) (.lf 16071411 18756910))) (.lf 25898404 30254417)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13583159 15815506) (.lf 16024372 18694886)) (.spT (.lf 13536755 15762778) (.lf 15969628 18632321))) (.lf 25822604 30135280)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13497148 15718344) (.lf 15922902 18579490)) (.spT (.lf 13395550 15602458) (.lf 15876208 18517231))) (.lf 25696713 29995240)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13356408 15552945) (.lf 15829816 18459200)) (.spT (.lf 13317162 15499467) (.lf 15783304 18397183))) (.lf 25758534 30023456)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13291146 15457049) (.lf 15752469 18349103)) (.spT (.lf 13239530 15391812) (.lf 15691295 18272635))) (.lf 25670644 29912371)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13152447 15293915) (.lf 15660588 18230276)) (.spT (.lf 13114064 15241548) (.lf 15614886 18169340))) (.lf 25570564 29778931)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13069309 15196675) (.lf 15561596 18114474)) (.spT (.lf 13037448 15150676) (.lf 15523660 18061363))) (.lf 25470873 29656041)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12999327 15097212) (.lf 15478269 17999388)) (.spT (.lf 12961206 15060332) (.lf 15432878 17953997))) (.lf 25396396 29549245)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12930414 15013733) (.lf 15396214 17900523)) (.spT (.lf 12832493 14901982) (.lf 15351019 17840264))) (.lf 25365998 29574491)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12799724 14872409) (.lf 15311819 17803187)) (.spT (.lf 12768657 14820059) (.lf 15274655 17743723))) (.lf 25371040 29477829)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12731333 14774403) (.lf 15230006 17689521)) (.spT (.lf 12700372 14737047) (.lf 15192968 17645076))) (.lf 25284576 29368822)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12669392 14694728) (.lf 15155909 17595664)) (.spT (.lf 12638521 14598423) (.lf 15118979 17551348))) (.lf 25210608 29262956)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p12 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12613757 14557738) (.lf 15089354 17504878)) (.spT (.lf 12576838 14522200) (.lf 15045190 17460714))) (.lf 25124388 29154350)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p13 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12435005 14481421) (.lf 15015855 17414205)) (.spT (.lf 12398539 14431308) (.lf 14971820 17355492))) (.lf 25050889 29058954)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p14 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12365433 14397165) (.lf 14931843 17313541)) (.spT (.spC (.lf 12341446 14359374) (.lf 12341446 14359374)) (.lf 14902878 17270092))) (.spC (.lf 25055677 29119980) (.lf 25055677 29119980))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p15 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12317318 14323608) (.lf 12317318 14263465)) (.lf 14873742 17228636)) (.spT (.spC (.lf 12281442 14230816) (.spT (.lf 11941093 11941093) (.lf 12281442 14224819))) (.lf 14830421 17185314))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_43_p16 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 25060242 29014994) (.lf 25060242 29014994)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_43 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13606579 15929805) (.lf 16126315 18827502)) (.spT (.lf 13623032 15869079) (.lf 16071411 18756910))) (.lf 25898404 30254417)) (.spT (.spC (.spT (.lf 13583159 15815506) (.lf 16024372 18694886)) (.spT (.lf 13536755 15762778) (.lf 15969628 18632321))) (.lf 25822604 30135280))) (.spC (.spT (.spC (.spT (.lf 13497148 15718344) (.lf 15922902 18579490)) (.spT (.lf 13395550 15602458) (.lf 15876208 18517231))) (.lf 25696713 29995240)) (.spT (.spC (.spT (.lf 13356408 15552945) (.lf 15829816 18459200)) (.spT (.lf 13317162 15499467) (.lf 15783304 18397183))) (.lf 25758534 30023456)))) (.spC (.spC (.spT (.spC (.spT (.lf 13291146 15457049) (.lf 15752469 18349103)) (.spT (.lf 13239530 15391812) (.lf 15691295 18272635))) (.lf 25670644 29912371)) (.spT (.spC (.spT (.lf 13152447 15293915) (.lf 15660588 18230276)) (.spT (.lf 13114064 15241548) (.lf 15614886 18169340))) (.lf 25570564 29778931))) (.spC (.spT (.spC (.spT (.lf 13069309 15196675) (.lf 15561596 18114474)) (.spT (.lf 13037448 15150676) (.lf 15523660 18061363))) (.lf 25470873 29656041)) (.spT (.spC (.spT (.lf 12999327 15097212) (.lf 15478269 17999388)) (.spT (.lf 12961206 15060332) (.lf 15432878 17953997))) (.lf 25396396 29549245))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12930414 15013733) (.lf 15396214 17900523)) (.spT (.lf 12832493 14901982) (.lf 15351019 17840264))) (.lf 25365998 29574491)) (.spT (.spC (.spT (.lf 12799724 14872409) (.lf 15311819 17803187)) (.spT (.lf 12768657 14820059) (.lf 15274655 17743723))) (.lf 25371040 29477829))) (.spC (.spT (.spC (.spT (.lf 12731333 14774403) (.lf 15230006 17689521)) (.spT (.lf 12700372 14737047) (.lf 15192968 17645076))) (.lf 25284576 29368822)) (.spT (.spC (.spT (.lf 12669392 14694728) (.lf 15155909 17595664)) (.spT (.lf 12638521 14598423) (.lf 15118979 17551348))) (.lf 25210608 29262956)))) (.spC (.spC (.spT (.spC (.spT (.lf 12613757 14557738) (.lf 15089354 17504878)) (.spT (.lf 12576838 14522200) (.lf 15045190 17460714))) (.lf 25124388 29154350)) (.spT (.spC (.spT (.lf 12435005 14481421) (.lf 15015855 17414205)) (.spT (.lf 12398539 14431308) (.lf 14971820 17355492))) (.lf 25050889 29058954))) (.spC (.spT (.spC (.spT (.lf 12365433 14397165) (.lf 14931843 17313541)) (.spT (.spC (.lf 12341446 14359374) (.lf 12341446 14359374)) (.lf 14902878 17270092))) (.spC (.lf 25055677 29119980) (.lf 25055677 29119980))) (.spT (.spC (.spT (.spC (.lf 12317318 14323608) (.lf 12317318 14263465)) (.lf 14873742 17228636)) (.spT (.spC (.lf 12281442 14230816) (.spT (.lf 11941093 11941093) (.lf 12281442 14224819))) (.lf 14830421 17185314))) (.spC (.lf 25060242 29014994) (.lf 25060242 29014994))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p0 c4_B2b_sub_43_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p2 c4_B2b_sub_43_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p4 c4_B2b_sub_43_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p6 c4_B2b_sub_43_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p8 c4_B2b_sub_43_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p10 c4_B2b_sub_43_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p12 c4_B2b_sub_43_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p14 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_43_p15 c4_B2b_sub_43_p16)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17296323 17296323) (.lf 18151716 21403890)) (.spT (.lf 17249861 17249861) (.lf 18116298 21350763))) (.spT (.lf 17180833 17180833) (.lf 18054199 21288664))) (.lf 30080064 30080064)) (.spT (.spC (.spT (.lf 17090012 17090012) (.lf 17973450 21168598)) (.spT (.lf 17000555 17000555) (.lf 17903650 21081348))) (.lf 27422339 32351771))) (.spC (.spT (.spC (.spT (.lf 16912430 16912430) (.lf 17825178 20981638)) (.spT (.lf 16825609 16825609) (.lf 17755820 20886270))) (.lf 27249030 32128812)) (.spT (.spC (.spT (.lf 16740063 16740063) (.lf 17686562 20795514)) (.spT (.lf 16655764 16655764) (.lf 17617609 20709322))) (.lf 27089834 31920659)))) (.spC (.spC (.spT (.spC (.spT (.lf 16572685 16572685) (.lf 17540306 20615714)) (.spT (.lf 16490800 16490800) (.lf 17480325 20530027))) (.lf 27018318 31822669)) (.spT (.spC (.spT (.lf 16410084 16410084) (.lf 17410841 20444693)) (.spT (.lf 16330511 16330511) (.lf 17334478 20359844))) (.lf 26886650 31632576))) (.spC (.spT (.spC (.spT (.lf 16252059 16252059) (.lf 17267142 20273715)) (.spT (.lf 16174702 16174702) (.lf 17208095 20197797))) (.lf 26815822 31524487)) (.spT (.spC (.spT (.lf 16098420 16098420) (.lf 17139351 20107094)) (.spT (.lf 16023190 16023190) (.lf 17080883 20031921))) (.lf 26685268 31346900))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15948989 15948989) (.lf 17017481 19949373)) (.spT (.lf 15875799 15875799) (.lf 16951006 19874589))) (.lf 26547270 31172601)) (.spT (.spC (.spT (.lf 15803597 15803597) (.lf 16893330 19797933)) (.spT (.lf 15732365 15732365) (.lf 16827212 19723550))) (.lf 26405168 30994145))) (.spC (.spT (.spC (.spT (.lf 15662083 15662083) (.lf 16775889 19647141)) (.spT (.lf 15592733 15592733) (.lf 16710422 19573491))) (.lf 26360454 30924264)) (.spT (.spC (.spT (.lf 15524296 15524296) (.lf 16658939 19502884)) (.spT (.lf 15456754 15456754) (.lf 16602221 19429960))) (.lf 26315925 30844146)))) (.spC (.spC (.spT (.spC (.spT (.lf 15390090 15390090) (.lf 16544930 19358283)) (.spT (.lf 15324288 15324288) (.lf 16488462 19285683))) (.lf 26199541 30681655)) (.spT (.spC (.spT (.lf 15259331 15259331) (.lf 16432172 19217944)) (.spT (.lf 15195203 15195203) (.lf 16383984 19153693))) (.lf 26084574 30531784))) (.spC (.spT (.spC (.spT (.lf 15131888 15131888) (.lf 16329637 19085265)) (.spT (.lf 15069371 15069371) (.lf 16274202 19013991))) (.lf 25983126 30468560)) (.spT (.spC (.spT (.lf 13761169 16111786) (.lf 16234374 18965484)) (.spT (.lf 13707727 16044060) (.lf 16171328 18886677))) (.lf 26021318 30399347)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13606579 15929805) (.lf 16126315 18827502)) (.spT (.lf 13623032 15869079) (.lf 16071411 18756910))) (.lf 25898404 30254417)) (.spT (.spC (.spT (.lf 13583159 15815506) (.lf 16024372 18694886)) (.spT (.lf 13536755 15762778) (.lf 15969628 18632321))) (.lf 25822604 30135280))) (.spC (.spT (.spC (.spT (.lf 13497148 15718344) (.lf 15922902 18579490)) (.spT (.lf 13395550 15602458) (.lf 15876208 18517231))) (.lf 25696713 29995240)) (.spT (.spC (.spT (.lf 13356408 15552945) (.lf 15829816 18459200)) (.spT (.lf 13317162 15499467) (.lf 15783304 18397183))) (.lf 25758534 30023456)))) (.spC (.spC (.spT (.spC (.spT (.lf 13291146 15457049) (.lf 15752469 18349103)) (.spT (.lf 13239530 15391812) (.lf 15691295 18272635))) (.lf 25670644 29912371)) (.spT (.spC (.spT (.lf 13152447 15293915) (.lf 15660588 18230276)) (.spT (.lf 13114064 15241548) (.lf 15614886 18169340))) (.lf 25570564 29778931))) (.spC (.spT (.spC (.spT (.lf 13069309 15196675) (.lf 15561596 18114474)) (.spT (.lf 13037448 15150676) (.lf 15523660 18061363))) (.lf 25470873 29656041)) (.spT (.spC (.spT (.lf 12999327 15097212) (.lf 15478269 17999388)) (.spT (.lf 12961206 15060332) (.lf 15432878 17953997))) (.lf 25396396 29549245))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12930414 15013733) (.lf 15396214 17900523)) (.spT (.lf 12832493 14901982) (.lf 15351019 17840264))) (.lf 25365998 29574491)) (.spT (.spC (.spT (.lf 12799724 14872409) (.lf 15311819 17803187)) (.spT (.lf 12768657 14820059) (.lf 15274655 17743723))) (.lf 25371040 29477829))) (.spC (.spT (.spC (.spT (.lf 12731333 14774403) (.lf 15230006 17689521)) (.spT (.lf 12700372 14737047) (.lf 15192968 17645076))) (.lf 25284576 29368822)) (.spT (.spC (.spT (.lf 12669392 14694728) (.lf 15155909 17595664)) (.spT (.lf 12638521 14598423) (.lf 15118979 17551348))) (.lf 25210608 29262956)))) (.spC (.spC (.spT (.spC (.spT (.lf 12613757 14557738) (.lf 15089354 17504878)) (.spT (.lf 12576838 14522200) (.lf 15045190 17460714))) (.lf 25124388 29154350)) (.spT (.spC (.spT (.lf 12435005 14481421) (.lf 15015855 17414205)) (.spT (.lf 12398539 14431308) (.lf 14971820 17355492))) (.lf 25050889 29058954))) (.spC (.spT (.spC (.spT (.lf 12365433 14397165) (.lf 14931843 17313541)) (.spT (.spC (.lf 12341446 14359374) (.lf 12341446 14359374)) (.lf 14902878 17270092))) (.spC (.lf 25055677 29119980) (.lf 25055677 29119980))) (.spT (.spC (.spT (.spC (.lf 12317318 14323608) (.lf 12317318 14263465)) (.lf 14873742 17228636)) (.spT (.spC (.lf 12281442 14230816) (.spT (.lf 11941093 11941093) (.lf 12281442 14224819))) (.lf 14830421 17185314))) (.spC (.lf 25060242 29014994) (.lf 25060242 29014994))))))) = true) :=
  ⟨c4_B2b_sub_42, c4_B2b_sub_43⟩
