-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:15.595496+00:00
-- url     : https://prove2.me/submissions/7e095de8-14ba-4ef0-943a-87e717e6bcc1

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_26_p0 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10230511 16894006) (.lf 12181446 20129702)) (.spT (.lf 10158042 16842375) (.lf 12151677 20070165))) (.lf 16090198 26606808)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p1 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10128333 16788028) (.lf 12116137 20006377)) (.spT (.lf 10098573 16643771) (.lf 12080536 19947042))) (.lf 16035283 26496977)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p2 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10081103 16641686) (.lf 12059637 19892135)) (.spT (.lf 10056503 16531998) (.lf 12030209 19821508))) (.lf 15988396 26387421)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p3 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10033678 16535663) (.lf 12002905 19770821)) (.spT (.lf 10004397 16439975) (.lf 11967877 19712441))) (.lf 15941601 26278232)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p4 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9984922 16395672) (.lf 11944580 19661768)) (.spT (.lf 9867503 16345421) (.lf 11915475 19603559))) (.lf 15895061 26161824)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p5 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9843457 16295053) (.lf 11886438 19545251)) (.spT (.lf 9916913 16249166) (.lf 11863223 19493016))) (.lf 15848585 26061124)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p6 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9887925 16198697) (.lf 11828546 19433066)) (.spT (.lf 9868575 16147157) (.lf 11805398 19375196))) (.lf 15802259 25953040)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p7 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9757288 16011231) (.lf 11782386 19325027)) (.spT (.lf 9738175 15971562) (.lf 11759306 19278867))) (.lf 15756008 25860539)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p8 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9709618 15927147) (.lf 11724822 19224753)) (.spT (.lf 9690561 15876088) (.lf 11701810 19167222))) (.lf 15709804 25752606)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p9 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9664997 15838208) (.lf 11670940 19120660)) (.spT (.lf 9646194 15787829) (.lf 11648234 19063895))) (.lf 15663869 25660736)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p10 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9627372 15749395) (.lf 11625506 19019068)) (.spT (.lf 9608605 15704779) (.lf 11602844 18968079))) (.lf 15633305 25569045)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p11 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9589838 15621970) (.lf 11580182 18924131)) (.spT (.lf 9571126 15571924) (.lf 11557587 18867642))) (.lf 15587549 25477533)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p12 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9544347 15528392) (.lf 11525249 18814889)) (.spT (.lf 9480953 15445230) (.lf 11502957 18770304))) (.lf 15542177 25371745)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p13 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9417608 15411033) (.lf 11480512 18729618)) (.spT (.lf 9399356 15372966) (.lf 11458263 18685120))) (.lf 15511851 25295929)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p14 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9384223 15323061) (.lf 11439815 18629882)) (.spT (.lf 9361234 15291926) (.lf 11411790 18590647))) (.lf 15466510 25205261)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_26_p15 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9344452 15239842) (.lf 11391332 18532649)) (.spT (.lf 9326307 15207527) (.lf 11369213 18493940))) (.lf 15421242 25114725)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_26 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10230511 16894006) (.lf 12181446 20129702)) (.spT (.lf 10158042 16842375) (.lf 12151677 20070165))) (.lf 16090198 26606808)) (.spT (.spC (.spT (.lf 10128333 16788028) (.lf 12116137 20006377)) (.spT (.lf 10098573 16643771) (.lf 12080536 19947042))) (.lf 16035283 26496977))) (.spC (.spT (.spC (.spT (.lf 10081103 16641686) (.lf 12059637 19892135)) (.spT (.lf 10056503 16531998) (.lf 12030209 19821508))) (.lf 15988396 26387421)) (.spT (.spC (.spT (.lf 10033678 16535663) (.lf 12002905 19770821)) (.spT (.lf 10004397 16439975) (.lf 11967877 19712441))) (.lf 15941601 26278232)))) (.spC (.spC (.spT (.spC (.spT (.lf 9984922 16395672) (.lf 11944580 19661768)) (.spT (.lf 9867503 16345421) (.lf 11915475 19603559))) (.lf 15895061 26161824)) (.spT (.spC (.spT (.lf 9843457 16295053) (.lf 11886438 19545251)) (.spT (.lf 9916913 16249166) (.lf 11863223 19493016))) (.lf 15848585 26061124))) (.spC (.spT (.spC (.spT (.lf 9887925 16198697) (.lf 11828546 19433066)) (.spT (.lf 9868575 16147157) (.lf 11805398 19375196))) (.lf 15802259 25953040)) (.spT (.spC (.spT (.lf 9757288 16011231) (.lf 11782386 19325027)) (.spT (.lf 9738175 15971562) (.lf 11759306 19278867))) (.lf 15756008 25860539))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9709618 15927147) (.lf 11724822 19224753)) (.spT (.lf 9690561 15876088) (.lf 11701810 19167222))) (.lf 15709804 25752606)) (.spT (.spC (.spT (.lf 9664997 15838208) (.lf 11670940 19120660)) (.spT (.lf 9646194 15787829) (.lf 11648234 19063895))) (.lf 15663869 25660736))) (.spC (.spT (.spC (.spT (.lf 9627372 15749395) (.lf 11625506 19019068)) (.spT (.lf 9608605 15704779) (.lf 11602844 18968079))) (.lf 15633305 25569045)) (.spT (.spC (.spT (.lf 9589838 15621970) (.lf 11580182 18924131)) (.spT (.lf 9571126 15571924) (.lf 11557587 18867642))) (.lf 15587549 25477533)))) (.spC (.spC (.spT (.spC (.spT (.lf 9544347 15528392) (.lf 11525249 18814889)) (.spT (.lf 9480953 15445230) (.lf 11502957 18770304))) (.lf 15542177 25371745)) (.spT (.spC (.spT (.lf 9417608 15411033) (.lf 11480512 18729618)) (.spT (.lf 9399356 15372966) (.lf 11458263 18685120))) (.lf 15511851 25295929))) (.spC (.spT (.spC (.spT (.lf 9384223 15323061) (.lf 11439815 18629882)) (.spT (.lf 9361234 15291926) (.lf 11411790 18590647))) (.lf 15466510 25205261)) (.spT (.spC (.spT (.lf 9344452 15239842) (.lf 11391332 18532649)) (.spT (.lf 9326307 15207527) (.lf 11369213 18493940))) (.lf 15421242 25114725)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p0 c4_B7_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p2 c4_B7_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p4 c4_B7_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p6 c4_B7_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p8 c4_B7_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p10 c4_B7_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p12 c4_B7_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B7_sub_26_p14 c4_B7_sub_26_p15))))

private theorem c4_B7_sub_27_p0 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9308267 15172428) (.lf 11347221 18452484)) (.spT (.lf 9290158 15134657) (.lf 11325144 18408332))) (.lf 15391412 25032867)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p1 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9272048 15093478) (.lf 11303068 18360771)) (.spT (.lf 9253974 15055780) (.lf 11281035 18316704))) (.lf 15361409 24950359)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p2 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9235908 14931222) (.lf 11259012 18273742)) (.spT (.lf 9217887 14888314) (.lf 11237043 18224312))) (.lf 15316463 24860527)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p3 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9199901 14898793) (.lf 11215118 18184472)) (.spT (.lf 9138192 14817641) (.lf 11193192 18140620))) (.lf 15286578 24785812)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p4 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9129293 14782365) (.lf 11182292 18102108)) (.spT (.lf 9111428 14745095) (.lf 11160409 18058341))) (.lf 15256750 24711286)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p5 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9093693 14718465) (.lf 11138686 18025263)) (.spT (.lf 9075880 14681305) (.lf 11116867 17981625))) (.lf 15212139 24636935)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p6 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9058540 14604469) (.lf 11095628 17941826)) (.spT (.lf 9040951 14567859) (.lf 11074083 17898736))) (.lf 15182443 24562599)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p7 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8988855 14534854) (.lf 11063206 17862459)) (.spT (.lf 8971384 14498316) (.lf 11041703 17819453))) (.lf 15152789 24481053)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p8 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8953969 14462737) (.lf 11020269 17777428)) (.spT (.lf 8927813 14429498) (.lf 10988078 17734505))) (.lf 15123376 24415366)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p9 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8919095 14396740) (.lf 10977347 17698520)) (.spT (.lf 8910393 14324994) (.lf 10966638 17666391))) (.lf 15093867 24334216)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p10 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8892973 14294107) (.lf 10945198 17628972)) (.spT (.lf 8875604 14263210) (.lf 10923820 17591561))) (.lf 15064358 24267842)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p11 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8824324 14231476) (.lf 10913173 17556583)) (.spT (.lf 8807072 14195305) (.lf 10891838 17513912))) (.lf 15034964 24209054)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p12 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8789188 14120497) (.lf 10869720 17474825)) (.spT (.lf 8780671 14092149) (.lf 10859187 17443227))) (.lf 15005856 24136054)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p13 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8763538 14059572) (.lf 10837999 17404111)) (.spT (.lf 8755038 14031280) (.lf 10827487 17372574))) (.lf 14976576 24062855)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p14 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8737965 14002931) (.lf 10806373 17337710)) (.spT (.lf 8720998 13972685) (.lf 10785389 17300989))) (.lf 14947371 24004453)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_27_p15 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8708230 13943361) (.lf 10769598 17266792)) (.spT (.lf 8670294 13897405) (.lf 10748646 17235363))) (.lf 14925486 23946093)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_27 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9308267 15172428) (.lf 11347221 18452484)) (.spT (.lf 9290158 15134657) (.lf 11325144 18408332))) (.lf 15391412 25032867)) (.spT (.spC (.spT (.lf 9272048 15093478) (.lf 11303068 18360771)) (.spT (.lf 9253974 15055780) (.lf 11281035 18316704))) (.lf 15361409 24950359))) (.spC (.spT (.spC (.spT (.lf 9235908 14931222) (.lf 11259012 18273742)) (.spT (.lf 9217887 14888314) (.lf 11237043 18224312))) (.lf 15316463 24860527)) (.spT (.spC (.spT (.lf 9199901 14898793) (.lf 11215118 18184472)) (.spT (.lf 9138192 14817641) (.lf 11193192 18140620))) (.lf 15286578 24785812)))) (.spC (.spC (.spT (.spC (.spT (.lf 9129293 14782365) (.lf 11182292 18102108)) (.spT (.lf 9111428 14745095) (.lf 11160409 18058341))) (.lf 15256750 24711286)) (.spT (.spC (.spT (.lf 9093693 14718465) (.lf 11138686 18025263)) (.spT (.lf 9075880 14681305) (.lf 11116867 17981625))) (.lf 15212139 24636935))) (.spC (.spT (.spC (.spT (.lf 9058540 14604469) (.lf 11095628 17941826)) (.spT (.lf 9040951 14567859) (.lf 11074083 17898736))) (.lf 15182443 24562599)) (.spT (.spC (.spT (.lf 8988855 14534854) (.lf 11063206 17862459)) (.spT (.lf 8971384 14498316) (.lf 11041703 17819453))) (.lf 15152789 24481053))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8953969 14462737) (.lf 11020269 17777428)) (.spT (.lf 8927813 14429498) (.lf 10988078 17734505))) (.lf 15123376 24415366)) (.spT (.spC (.spT (.lf 8919095 14396740) (.lf 10977347 17698520)) (.spT (.lf 8910393 14324994) (.lf 10966638 17666391))) (.lf 15093867 24334216))) (.spC (.spT (.spC (.spT (.lf 8892973 14294107) (.lf 10945198 17628972)) (.spT (.lf 8875604 14263210) (.lf 10923820 17591561))) (.lf 15064358 24267842)) (.spT (.spC (.spT (.lf 8824324 14231476) (.lf 10913173 17556583)) (.spT (.lf 8807072 14195305) (.lf 10891838 17513912))) (.lf 15034964 24209054)))) (.spC (.spC (.spT (.spC (.spT (.lf 8789188 14120497) (.lf 10869720 17474825)) (.spT (.lf 8780671 14092149) (.lf 10859187 17443227))) (.lf 15005856 24136054)) (.spT (.spC (.spT (.lf 8763538 14059572) (.lf 10837999 17404111)) (.spT (.lf 8755038 14031280) (.lf 10827487 17372574))) (.lf 14976576 24062855))) (.spC (.spT (.spC (.spT (.lf 8737965 14002931) (.lf 10806373 17337710)) (.spT (.lf 8720998 13972685) (.lf 10785389 17300989))) (.lf 14947371 24004453)) (.spT (.spC (.spT (.lf 8708230 13943361) (.lf 10769598 17266792)) (.spT (.lf 8670294 13897405) (.lf 10748646 17235363))) (.lf 14925486 23946093)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p0 c4_B7_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p2 c4_B7_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p4 c4_B7_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p6 c4_B7_sub_27_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p8 c4_B7_sub_27_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p10 c4_B7_sub_27_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p12 c4_B7_sub_27_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B7_sub_27_p14 c4_B7_sub_27_p15))))

private theorem c4_B7_sub_28_p0 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33209349 57236647) (.lf 33209349 57236647)) (.spC (.lf 32886929 56333869) (.lf 32886929 56333869))) (.spC (.spC (.lf 32662641 55597899) (.lf 32662641 55597899)) (.spC (.lf 32408457 54962439) (.lf 32408457 54962439)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_28_p1 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32222551 54339662) (.lf 32222551 54339662)) (.spC (.lf 32065521 53805760) (.lf 32065521 53805760))) (.spC (.spC (.lf 31940721 53337478) (.lf 31940721 53337478)) (.spC (.lf 31816196 52932771) (.lf 31816196 52932771)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_28_p2 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31789790 52574707) (.lf 31789790 52574707)) (.spC (.lf 31696837 52233881) (.lf 31696837 52233881))) (.spC (.lf 31604126 51770326) (.spC (.lf 31604126 51646872) (.lf 31604126 51646872)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_28_p3 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31573323 51307554) (.lf 31557907 51184220)) (.spC (.lf 31542520 50876308) (.lf 31542520 50783899))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_28 :
    evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 33209349 57236647) (.lf 33209349 57236647)) (.spC (.lf 32886929 56333869) (.lf 32886929 56333869))) (.spC (.spC (.lf 32662641 55597899) (.lf 32662641 55597899)) (.spC (.lf 32408457 54962439) (.lf 32408457 54962439)))) (.spC (.spC (.spC (.lf 32222551 54339662) (.lf 32222551 54339662)) (.spC (.lf 32065521 53805760) (.lf 32065521 53805760))) (.spC (.spC (.lf 31940721 53337478) (.lf 31940721 53337478)) (.spC (.lf 31816196 52932771) (.lf 31816196 52932771))))) (.spC (.spC (.spC (.spC (.lf 31789790 52574707) (.lf 31789790 52574707)) (.spC (.lf 31696837 52233881) (.lf 31696837 52233881))) (.spC (.lf 31604126 51770326) (.spC (.lf 31604126 51646872) (.lf 31604126 51646872)))) (.spC (.spC (.lf 31573323 51307554) (.lf 31557907 51184220)) (.spC (.lf 31542520 50876308) (.lf 31542520 50783899))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B7_sub_28_p0 c4_B7_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B7_sub_28_p2 c4_B7_sub_28_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10230511 16894006) (.lf 12181446 20129702)) (.spT (.lf 10158042 16842375) (.lf 12151677 20070165))) (.lf 16090198 26606808)) (.spT (.spC (.spT (.lf 10128333 16788028) (.lf 12116137 20006377)) (.spT (.lf 10098573 16643771) (.lf 12080536 19947042))) (.lf 16035283 26496977))) (.spC (.spT (.spC (.spT (.lf 10081103 16641686) (.lf 12059637 19892135)) (.spT (.lf 10056503 16531998) (.lf 12030209 19821508))) (.lf 15988396 26387421)) (.spT (.spC (.spT (.lf 10033678 16535663) (.lf 12002905 19770821)) (.spT (.lf 10004397 16439975) (.lf 11967877 19712441))) (.lf 15941601 26278232)))) (.spC (.spC (.spT (.spC (.spT (.lf 9984922 16395672) (.lf 11944580 19661768)) (.spT (.lf 9867503 16345421) (.lf 11915475 19603559))) (.lf 15895061 26161824)) (.spT (.spC (.spT (.lf 9843457 16295053) (.lf 11886438 19545251)) (.spT (.lf 9916913 16249166) (.lf 11863223 19493016))) (.lf 15848585 26061124))) (.spC (.spT (.spC (.spT (.lf 9887925 16198697) (.lf 11828546 19433066)) (.spT (.lf 9868575 16147157) (.lf 11805398 19375196))) (.lf 15802259 25953040)) (.spT (.spC (.spT (.lf 9757288 16011231) (.lf 11782386 19325027)) (.spT (.lf 9738175 15971562) (.lf 11759306 19278867))) (.lf 15756008 25860539))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9709618 15927147) (.lf 11724822 19224753)) (.spT (.lf 9690561 15876088) (.lf 11701810 19167222))) (.lf 15709804 25752606)) (.spT (.spC (.spT (.lf 9664997 15838208) (.lf 11670940 19120660)) (.spT (.lf 9646194 15787829) (.lf 11648234 19063895))) (.lf 15663869 25660736))) (.spC (.spT (.spC (.spT (.lf 9627372 15749395) (.lf 11625506 19019068)) (.spT (.lf 9608605 15704779) (.lf 11602844 18968079))) (.lf 15633305 25569045)) (.spT (.spC (.spT (.lf 9589838 15621970) (.lf 11580182 18924131)) (.spT (.lf 9571126 15571924) (.lf 11557587 18867642))) (.lf 15587549 25477533)))) (.spC (.spC (.spT (.spC (.spT (.lf 9544347 15528392) (.lf 11525249 18814889)) (.spT (.lf 9480953 15445230) (.lf 11502957 18770304))) (.lf 15542177 25371745)) (.spT (.spC (.spT (.lf 9417608 15411033) (.lf 11480512 18729618)) (.spT (.lf 9399356 15372966) (.lf 11458263 18685120))) (.lf 15511851 25295929))) (.spC (.spT (.spC (.spT (.lf 9384223 15323061) (.lf 11439815 18629882)) (.spT (.lf 9361234 15291926) (.lf 11411790 18590647))) (.lf 15466510 25205261)) (.spT (.spC (.spT (.lf 9344452 15239842) (.lf 11391332 18532649)) (.spT (.lf 9326307 15207527) (.lf 11369213 18493940))) (.lf 15421242 25114725)))))) = true) ∧
    (evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9308267 15172428) (.lf 11347221 18452484)) (.spT (.lf 9290158 15134657) (.lf 11325144 18408332))) (.lf 15391412 25032867)) (.spT (.spC (.spT (.lf 9272048 15093478) (.lf 11303068 18360771)) (.spT (.lf 9253974 15055780) (.lf 11281035 18316704))) (.lf 15361409 24950359))) (.spC (.spT (.spC (.spT (.lf 9235908 14931222) (.lf 11259012 18273742)) (.spT (.lf 9217887 14888314) (.lf 11237043 18224312))) (.lf 15316463 24860527)) (.spT (.spC (.spT (.lf 9199901 14898793) (.lf 11215118 18184472)) (.spT (.lf 9138192 14817641) (.lf 11193192 18140620))) (.lf 15286578 24785812)))) (.spC (.spC (.spT (.spC (.spT (.lf 9129293 14782365) (.lf 11182292 18102108)) (.spT (.lf 9111428 14745095) (.lf 11160409 18058341))) (.lf 15256750 24711286)) (.spT (.spC (.spT (.lf 9093693 14718465) (.lf 11138686 18025263)) (.spT (.lf 9075880 14681305) (.lf 11116867 17981625))) (.lf 15212139 24636935))) (.spC (.spT (.spC (.spT (.lf 9058540 14604469) (.lf 11095628 17941826)) (.spT (.lf 9040951 14567859) (.lf 11074083 17898736))) (.lf 15182443 24562599)) (.spT (.spC (.spT (.lf 8988855 14534854) (.lf 11063206 17862459)) (.spT (.lf 8971384 14498316) (.lf 11041703 17819453))) (.lf 15152789 24481053))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8953969 14462737) (.lf 11020269 17777428)) (.spT (.lf 8927813 14429498) (.lf 10988078 17734505))) (.lf 15123376 24415366)) (.spT (.spC (.spT (.lf 8919095 14396740) (.lf 10977347 17698520)) (.spT (.lf 8910393 14324994) (.lf 10966638 17666391))) (.lf 15093867 24334216))) (.spC (.spT (.spC (.spT (.lf 8892973 14294107) (.lf 10945198 17628972)) (.spT (.lf 8875604 14263210) (.lf 10923820 17591561))) (.lf 15064358 24267842)) (.spT (.spC (.spT (.lf 8824324 14231476) (.lf 10913173 17556583)) (.spT (.lf 8807072 14195305) (.lf 10891838 17513912))) (.lf 15034964 24209054)))) (.spC (.spC (.spT (.spC (.spT (.lf 8789188 14120497) (.lf 10869720 17474825)) (.spT (.lf 8780671 14092149) (.lf 10859187 17443227))) (.lf 15005856 24136054)) (.spT (.spC (.spT (.lf 8763538 14059572) (.lf 10837999 17404111)) (.spT (.lf 8755038 14031280) (.lf 10827487 17372574))) (.lf 14976576 24062855))) (.spC (.spT (.spC (.spT (.lf 8737965 14002931) (.lf 10806373 17337710)) (.spT (.lf 8720998 13972685) (.lf 10785389 17300989))) (.lf 14947371 24004453)) (.spT (.spC (.spT (.lf 8708230 13943361) (.lf 10769598 17266792)) (.spT (.lf 8670294 13897405) (.lf 10748646 17235363))) (.lf 14925486 23946093)))))) = true) ∧
    (evalC4Tree fn4_B7_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 33209349 57236647) (.lf 33209349 57236647)) (.spC (.lf 32886929 56333869) (.lf 32886929 56333869))) (.spC (.spC (.lf 32662641 55597899) (.lf 32662641 55597899)) (.spC (.lf 32408457 54962439) (.lf 32408457 54962439)))) (.spC (.spC (.spC (.lf 32222551 54339662) (.lf 32222551 54339662)) (.spC (.lf 32065521 53805760) (.lf 32065521 53805760))) (.spC (.spC (.lf 31940721 53337478) (.lf 31940721 53337478)) (.spC (.lf 31816196 52932771) (.lf 31816196 52932771))))) (.spC (.spC (.spC (.spC (.lf 31789790 52574707) (.lf 31789790 52574707)) (.spC (.lf 31696837 52233881) (.lf 31696837 52233881))) (.spC (.lf 31604126 51770326) (.spC (.lf 31604126 51646872) (.lf 31604126 51646872)))) (.spC (.spC (.lf 31573323 51307554) (.lf 31557907 51184220)) (.spC (.lf 31542520 50876308) (.lf 31542520 50783899))))) = true) :=
  ⟨c4_B7_sub_26, c4_B7_sub_27, c4_B7_sub_28⟩
