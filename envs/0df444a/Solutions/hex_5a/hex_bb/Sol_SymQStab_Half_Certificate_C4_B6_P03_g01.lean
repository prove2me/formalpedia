-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:41.105349+00:00
-- url     : https://prove2.me/submissions/ac407fc1-b649-482b-86bf-58acc41993b0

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_75_p0 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 16033060 20077082) (.lf 18488574 23182585)) (.spT (.lf 16033060 20041042) (.lf 18488574 23146545))) (.lf 28318244 35515972)) (.spT (.spT (.lf 15986180 20041631) (.lf 18434513 23030039)) (.lf 28290590 35441394))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p1 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15986134 20034338) (.lf 18434461 23058742)) (.spT (.lf 15954972 19968364) (.lf 18398526 22986872))) (.lf 28235362 35338064)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p2 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15923825 19913061) (.lf 18362609 22925677)) (.spT (.lf 15900499 19854711) (.lf 18335710 22862914))) (.lf 28180241 35234824)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p3 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15877234 19808961) (.lf 18308882 22812762)) (.spT (.lf 15853953 19750725) (.lf 18282036 22750122))) (.lf 28125255 35097892)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p4 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15830824 19700711) (.lf 18255364 22695731)) (.spT (.lf 15799844 19510644) (.lf 18219639 22642144))) (.lf 28070483 34983730)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p5 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15713373 19528350) (.lf 18201916 22585703)) (.spT (.lf 15682593 19480856) (.lf 18166261 22532220))) (.lf 28015711 34858639)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p6 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15659613 19424698) (.lf 18139642 22471591)) (.spT (.lf 15636573 19375803) (.lf 18112953 22418213))) (.lf 28051136 34756119)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p7 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15620334 19266954) (.lf 18094142 22376884)) (.spT (.lf 15597441 19280213) (.lf 18067624 22315009))) (.lf 28010086 34634507)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p8 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15537871 19167155) (.lf 18039433 22267683)) (.spT (.lf 15515177 19127771) (.lf 18013085 22223770))) (.lf 28059310 34625836)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p9 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15492453 19078743) (.lf 17986703 22170208)) (.spT (.lf 15469803 19030670) (.lf 17960407 22117615))) (.lf 28004560 34523882)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p10 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15419637 18987630) (.lf 17942850 22071558)) (.spT (.lf 15404593 18946876) (.lf 17925345 22027795))) (.lf 27963538 34413788)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p11 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15382039 18868787) (.lf 17899100 21980154)) (.spT (.lf 15351996 18822425) (.lf 17864141 21927715))) (.lf 27922596 34404646)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p12 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15337062 18759795) (.lf 17846763 21896922)) (.spT (.lf 15307048 18730873) (.lf 17811838 21827071))) (.lf 27895433 34309328)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p13 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15237558 18664911) (.lf 17811940 21795916)) (.spT (.lf 15207739 18618753) (.lf 17777083 21743630))) (.lf 27841003 34218960)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p14 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15188459 18591237) (.lf 17754545 21712153)) (.spT (.lf 15173713 18542555) (.lf 17737308 21660441))) (.lf 27992182 34123794)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_75_p15 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15144170 18493955) (.lf 17702774 21605770)) (.spT (.lf 15136804 18461027) (.lf 17694164 21571329))) (.lf 27964859 34039738)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_75 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16033060 20077082) (.lf 18488574 23182585)) (.spT (.lf 16033060 20041042) (.lf 18488574 23146545))) (.lf 28318244 35515972)) (.spT (.spT (.lf 15986180 20041631) (.lf 18434513 23030039)) (.lf 28290590 35441394))) (.spT (.spC (.spT (.lf 15986134 20034338) (.lf 18434461 23058742)) (.spT (.lf 15954972 19968364) (.lf 18398526 22986872))) (.lf 28235362 35338064))) (.spC (.spT (.spC (.spT (.lf 15923825 19913061) (.lf 18362609 22925677)) (.spT (.lf 15900499 19854711) (.lf 18335710 22862914))) (.lf 28180241 35234824)) (.spT (.spC (.spT (.lf 15877234 19808961) (.lf 18308882 22812762)) (.spT (.lf 15853953 19750725) (.lf 18282036 22750122))) (.lf 28125255 35097892)))) (.spC (.spC (.spT (.spC (.spT (.lf 15830824 19700711) (.lf 18255364 22695731)) (.spT (.lf 15799844 19510644) (.lf 18219639 22642144))) (.lf 28070483 34983730)) (.spT (.spC (.spT (.lf 15713373 19528350) (.lf 18201916 22585703)) (.spT (.lf 15682593 19480856) (.lf 18166261 22532220))) (.lf 28015711 34858639))) (.spC (.spT (.spC (.spT (.lf 15659613 19424698) (.lf 18139642 22471591)) (.spT (.lf 15636573 19375803) (.lf 18112953 22418213))) (.lf 28051136 34756119)) (.spT (.spC (.spT (.lf 15620334 19266954) (.lf 18094142 22376884)) (.spT (.lf 15597441 19280213) (.lf 18067624 22315009))) (.lf 28010086 34634507))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15537871 19167155) (.lf 18039433 22267683)) (.spT (.lf 15515177 19127771) (.lf 18013085 22223770))) (.lf 28059310 34625836)) (.spT (.spC (.spT (.lf 15492453 19078743) (.lf 17986703 22170208)) (.spT (.lf 15469803 19030670) (.lf 17960407 22117615))) (.lf 28004560 34523882))) (.spC (.spT (.spC (.spT (.lf 15419637 18987630) (.lf 17942850 22071558)) (.spT (.lf 15404593 18946876) (.lf 17925345 22027795))) (.lf 27963538 34413788)) (.spT (.spC (.spT (.lf 15382039 18868787) (.lf 17899100 21980154)) (.spT (.lf 15351996 18822425) (.lf 17864141 21927715))) (.lf 27922596 34404646)))) (.spC (.spC (.spT (.spC (.spT (.lf 15337062 18759795) (.lf 17846763 21896922)) (.spT (.lf 15307048 18730873) (.lf 17811838 21827071))) (.lf 27895433 34309328)) (.spT (.spC (.spT (.lf 15237558 18664911) (.lf 17811940 21795916)) (.spT (.lf 15207739 18618753) (.lf 17777083 21743630))) (.lf 27841003 34218960))) (.spC (.spT (.spC (.spT (.lf 15188459 18591237) (.lf 17754545 21712153)) (.spT (.lf 15173713 18542555) (.lf 17737308 21660441))) (.lf 27992182 34123794)) (.spT (.spC (.spT (.lf 15144170 18493955) (.lf 17702774 21605770)) (.spT (.lf 15136804 18461027) (.lf 17694164 21571329))) (.lf 27964859 34039738)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p0 c4_B6_sub_75_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p2 c4_B6_sub_75_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p4 c4_B6_sub_75_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p6 c4_B6_sub_75_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p8 c4_B6_sub_75_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p10 c4_B6_sub_75_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p12 c4_B6_sub_75_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B6_sub_75_p14 c4_B6_sub_75_p15))))

private theorem c4_B6_sub_76_p0 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15122840 18420483) (.lf 17677840 21527916)) (.spT (.lf 15108129 18371917) (.lf 17660644 21476327))) (.lf 27925470 33944370)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p1 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15093382 18337620) (.lf 17643405 21438999)) (.spT (.lf 15078685 18306280) (.lf 17626226 21404640))) (.lf 27898213 33860514)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p2 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15056615 18267982) (.lf 17600427 21361807)) (.spT (.lf 15041940 18228111) (.lf 17583273 21318921))) (.lf 27857379 33773717)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p3 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15027251 18187827) (.lf 17566102 21275619)) (.spT (.lf 14944040 18088014) (.lf 17548964 21241343))) (.lf 27830175 33701114)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p4 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14922170 18046839) (.lf 17523282 21195553)) (.spT (.lf 14907591 18015673) (.lf 17506161 21161312))) (.lf 27803024 33617487)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p5 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14900315 17982568) (.lf 17497618 21126671)) (.spT (.lf 14885750 17951433) (.lf 17480513 21092462))) (.lf 27775872 33545026)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p6 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14863930 17909832) (.lf 17454891 21046258)) (.spT (.lf 14849372 17878712) (.lf 17437795 21012066))) (.lf 27762323 33475651)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p7 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14834849 17844191) (.lf 17420740 20974480)) (.spT (.lf 14813023 17806078) (.lf 17395109 20931762))) (.lf 27748774 33406352)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p8 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14780661 17776379) (.lf 17397008 20902404)) (.spT (.lf 14800257 17745633) (.lf 17380118 20868623))) (.lf 27884850 33508082)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p9 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14718048 17648441) (.lf 17363228 20836222)) (.spT (.lf 14703731 17668631) (.lf 17346337 20785551))) (.lf 27884850 33441900)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p10 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14696499 17579242) (.lf 17337806 20762354)) (.spT (.lf 14682203 17548607) (.lf 17320940 20728623))) (.lf 27844023 33366442)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p11 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14667907 17513498) (.lf 17304074 20690418)) (.spT (.lf 14653611 17482863) (.lf 17287209 20656686))) (.lf 27844023 33311371)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p12 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14646435 17449207) (.lf 17278743 20621477)) (.spT (.lf 14632145 17418588) (.lf 17261886 20587762))) (.lf 27830387 33253107)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p13 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14610722 17388146) (.lf 17236612 20552680)) (.spT (.lf 14610722 17362872) (.lf 17236612 20527407))) (.lf 27816805 33194994)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p14 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14569946 17337833) (.lf 17228204 20500824)) (.spT (.lf 14555704 17307244) (.lf 17211363 20467142))) (.lf 27803236 33136971)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_76_p15 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14545186 17274402) (.lf 17198927 20432017)) (.spT (.lf 14531023 17243983) (.lf 17182180 20398523))) (.lf 27789666 33078916)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_76 :
    evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15122840 18420483) (.lf 17677840 21527916)) (.spT (.lf 15108129 18371917) (.lf 17660644 21476327))) (.lf 27925470 33944370)) (.spT (.spC (.spT (.lf 15093382 18337620) (.lf 17643405 21438999)) (.spT (.lf 15078685 18306280) (.lf 17626226 21404640))) (.lf 27898213 33860514))) (.spC (.spT (.spC (.spT (.lf 15056615 18267982) (.lf 17600427 21361807)) (.spT (.lf 15041940 18228111) (.lf 17583273 21318921))) (.lf 27857379 33773717)) (.spT (.spC (.spT (.lf 15027251 18187827) (.lf 17566102 21275619)) (.spT (.lf 14944040 18088014) (.lf 17548964 21241343))) (.lf 27830175 33701114)))) (.spC (.spC (.spT (.spC (.spT (.lf 14922170 18046839) (.lf 17523282 21195553)) (.spT (.lf 14907591 18015673) (.lf 17506161 21161312))) (.lf 27803024 33617487)) (.spT (.spC (.spT (.lf 14900315 17982568) (.lf 17497618 21126671)) (.spT (.lf 14885750 17951433) (.lf 17480513 21092462))) (.lf 27775872 33545026))) (.spC (.spT (.spC (.spT (.lf 14863930 17909832) (.lf 17454891 21046258)) (.spT (.lf 14849372 17878712) (.lf 17437795 21012066))) (.lf 27762323 33475651)) (.spT (.spC (.spT (.lf 14834849 17844191) (.lf 17420740 20974480)) (.spT (.lf 14813023 17806078) (.lf 17395109 20931762))) (.lf 27748774 33406352))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14780661 17776379) (.lf 17397008 20902404)) (.spT (.lf 14800257 17745633) (.lf 17380118 20868623))) (.lf 27884850 33508082)) (.spT (.spC (.spT (.lf 14718048 17648441) (.lf 17363228 20836222)) (.spT (.lf 14703731 17668631) (.lf 17346337 20785551))) (.lf 27884850 33441900))) (.spC (.spT (.spC (.spT (.lf 14696499 17579242) (.lf 17337806 20762354)) (.spT (.lf 14682203 17548607) (.lf 17320940 20728623))) (.lf 27844023 33366442)) (.spT (.spC (.spT (.lf 14667907 17513498) (.lf 17304074 20690418)) (.spT (.lf 14653611 17482863) (.lf 17287209 20656686))) (.lf 27844023 33311371)))) (.spC (.spC (.spT (.spC (.spT (.lf 14646435 17449207) (.lf 17278743 20621477)) (.spT (.lf 14632145 17418588) (.lf 17261886 20587762))) (.lf 27830387 33253107)) (.spT (.spC (.spT (.lf 14610722 17388146) (.lf 17236612 20552680)) (.spT (.lf 14610722 17362872) (.lf 17236612 20527407))) (.lf 27816805 33194994))) (.spC (.spT (.spC (.spT (.lf 14569946 17337833) (.lf 17228204 20500824)) (.spT (.lf 14555704 17307244) (.lf 17211363 20467142))) (.lf 27803236 33136971)) (.spT (.spC (.spT (.lf 14545186 17274402) (.lf 17198927 20432017)) (.spT (.lf 14531023 17243983) (.lf 17182180 20398523))) (.lf 27789666 33078916)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p0 c4_B6_sub_76_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p2 c4_B6_sub_76_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p4 c4_B6_sub_76_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p6 c4_B6_sub_76_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p8 c4_B6_sub_76_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p10 c4_B6_sub_76_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p12 c4_B6_sub_76_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B6_sub_76_p14 c4_B6_sub_76_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16033060 20077082) (.lf 18488574 23182585)) (.spT (.lf 16033060 20041042) (.lf 18488574 23146545))) (.lf 28318244 35515972)) (.spT (.spT (.lf 15986180 20041631) (.lf 18434513 23030039)) (.lf 28290590 35441394))) (.spT (.spC (.spT (.lf 15986134 20034338) (.lf 18434461 23058742)) (.spT (.lf 15954972 19968364) (.lf 18398526 22986872))) (.lf 28235362 35338064))) (.spC (.spT (.spC (.spT (.lf 15923825 19913061) (.lf 18362609 22925677)) (.spT (.lf 15900499 19854711) (.lf 18335710 22862914))) (.lf 28180241 35234824)) (.spT (.spC (.spT (.lf 15877234 19808961) (.lf 18308882 22812762)) (.spT (.lf 15853953 19750725) (.lf 18282036 22750122))) (.lf 28125255 35097892)))) (.spC (.spC (.spT (.spC (.spT (.lf 15830824 19700711) (.lf 18255364 22695731)) (.spT (.lf 15799844 19510644) (.lf 18219639 22642144))) (.lf 28070483 34983730)) (.spT (.spC (.spT (.lf 15713373 19528350) (.lf 18201916 22585703)) (.spT (.lf 15682593 19480856) (.lf 18166261 22532220))) (.lf 28015711 34858639))) (.spC (.spT (.spC (.spT (.lf 15659613 19424698) (.lf 18139642 22471591)) (.spT (.lf 15636573 19375803) (.lf 18112953 22418213))) (.lf 28051136 34756119)) (.spT (.spC (.spT (.lf 15620334 19266954) (.lf 18094142 22376884)) (.spT (.lf 15597441 19280213) (.lf 18067624 22315009))) (.lf 28010086 34634507))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15537871 19167155) (.lf 18039433 22267683)) (.spT (.lf 15515177 19127771) (.lf 18013085 22223770))) (.lf 28059310 34625836)) (.spT (.spC (.spT (.lf 15492453 19078743) (.lf 17986703 22170208)) (.spT (.lf 15469803 19030670) (.lf 17960407 22117615))) (.lf 28004560 34523882))) (.spC (.spT (.spC (.spT (.lf 15419637 18987630) (.lf 17942850 22071558)) (.spT (.lf 15404593 18946876) (.lf 17925345 22027795))) (.lf 27963538 34413788)) (.spT (.spC (.spT (.lf 15382039 18868787) (.lf 17899100 21980154)) (.spT (.lf 15351996 18822425) (.lf 17864141 21927715))) (.lf 27922596 34404646)))) (.spC (.spC (.spT (.spC (.spT (.lf 15337062 18759795) (.lf 17846763 21896922)) (.spT (.lf 15307048 18730873) (.lf 17811838 21827071))) (.lf 27895433 34309328)) (.spT (.spC (.spT (.lf 15237558 18664911) (.lf 17811940 21795916)) (.spT (.lf 15207739 18618753) (.lf 17777083 21743630))) (.lf 27841003 34218960))) (.spC (.spT (.spC (.spT (.lf 15188459 18591237) (.lf 17754545 21712153)) (.spT (.lf 15173713 18542555) (.lf 17737308 21660441))) (.lf 27992182 34123794)) (.spT (.spC (.spT (.lf 15144170 18493955) (.lf 17702774 21605770)) (.spT (.lf 15136804 18461027) (.lf 17694164 21571329))) (.lf 27964859 34039738)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15122840 18420483) (.lf 17677840 21527916)) (.spT (.lf 15108129 18371917) (.lf 17660644 21476327))) (.lf 27925470 33944370)) (.spT (.spC (.spT (.lf 15093382 18337620) (.lf 17643405 21438999)) (.spT (.lf 15078685 18306280) (.lf 17626226 21404640))) (.lf 27898213 33860514))) (.spC (.spT (.spC (.spT (.lf 15056615 18267982) (.lf 17600427 21361807)) (.spT (.lf 15041940 18228111) (.lf 17583273 21318921))) (.lf 27857379 33773717)) (.spT (.spC (.spT (.lf 15027251 18187827) (.lf 17566102 21275619)) (.spT (.lf 14944040 18088014) (.lf 17548964 21241343))) (.lf 27830175 33701114)))) (.spC (.spC (.spT (.spC (.spT (.lf 14922170 18046839) (.lf 17523282 21195553)) (.spT (.lf 14907591 18015673) (.lf 17506161 21161312))) (.lf 27803024 33617487)) (.spT (.spC (.spT (.lf 14900315 17982568) (.lf 17497618 21126671)) (.spT (.lf 14885750 17951433) (.lf 17480513 21092462))) (.lf 27775872 33545026))) (.spC (.spT (.spC (.spT (.lf 14863930 17909832) (.lf 17454891 21046258)) (.spT (.lf 14849372 17878712) (.lf 17437795 21012066))) (.lf 27762323 33475651)) (.spT (.spC (.spT (.lf 14834849 17844191) (.lf 17420740 20974480)) (.spT (.lf 14813023 17806078) (.lf 17395109 20931762))) (.lf 27748774 33406352))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14780661 17776379) (.lf 17397008 20902404)) (.spT (.lf 14800257 17745633) (.lf 17380118 20868623))) (.lf 27884850 33508082)) (.spT (.spC (.spT (.lf 14718048 17648441) (.lf 17363228 20836222)) (.spT (.lf 14703731 17668631) (.lf 17346337 20785551))) (.lf 27884850 33441900))) (.spC (.spT (.spC (.spT (.lf 14696499 17579242) (.lf 17337806 20762354)) (.spT (.lf 14682203 17548607) (.lf 17320940 20728623))) (.lf 27844023 33366442)) (.spT (.spC (.spT (.lf 14667907 17513498) (.lf 17304074 20690418)) (.spT (.lf 14653611 17482863) (.lf 17287209 20656686))) (.lf 27844023 33311371)))) (.spC (.spC (.spT (.spC (.spT (.lf 14646435 17449207) (.lf 17278743 20621477)) (.spT (.lf 14632145 17418588) (.lf 17261886 20587762))) (.lf 27830387 33253107)) (.spT (.spC (.spT (.lf 14610722 17388146) (.lf 17236612 20552680)) (.spT (.lf 14610722 17362872) (.lf 17236612 20527407))) (.lf 27816805 33194994))) (.spC (.spT (.spC (.spT (.lf 14569946 17337833) (.lf 17228204 20500824)) (.spT (.lf 14555704 17307244) (.lf 17211363 20467142))) (.lf 27803236 33136971)) (.spT (.spC (.spT (.lf 14545186 17274402) (.lf 17198927 20432017)) (.spT (.lf 14531023 17243983) (.lf 17182180 20398523))) (.lf 27789666 33078916)))))) = true) :=
  ⟨c4_B6_sub_75, c4_B6_sub_76⟩
