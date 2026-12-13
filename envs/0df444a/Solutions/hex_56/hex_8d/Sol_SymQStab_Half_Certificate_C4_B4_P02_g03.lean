-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:45.621516+00:00
-- url     : https://prove2.me/submissions/cee0366a-c5de-4d36-bb2d-aa02a65f8783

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

private theorem c4_B4_sub_55_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13999083 17565200) (.lf 16439290 20583350)) (.spT (.lf 13826738 17311735) (.lf 16463465 20655877))) (.lf 26692302 33511119)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13773375 17277154) (.lf 16324000 20465435)) (.spT (.lf 13759937 17224524) (.lf 16308074 20473398))) (.lf 26427443 33153481)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13729353 17227309) (.lf 16196840 20327486)) (.spT (.lf 13589544 17048613) (.lf 16181038 20335386))) (.lf 26221580 32916695)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13579693 17018628) (.lf 16094451 20224945)) (.spT (.lf 13520046 17008902) (.lf 16023758 20138542))) (.lf 26151031 32921376)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13474009 16907295) (.lf 15969196 20088658)) (.spT (.lf 13385435 16835656) (.lf 15938006 20073063))) (.lf 25960180 32700228)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13352625 16768899) (.lf 15825333 19921602)) (.spT (.lf 13290807 16737930) (.lf 15825333 19952451))) (.lf 25808513 32540907)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13213076 16634571) (.lf 15732779 19830292)) (.spT (.lf 13168112 16591907) (.lf 15679240 19776753))) (.lf 25675948 32397575)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13103726 16507971) (.lf 15602577 19677245)) (.spT (.lf 13059026 16465558) (.lf 15549351 19624020))) (.lf 25525503 32239324)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13017260 16411944) (.lf 15499621 19560305)) (.spT (.lf 12979161 16390916) (.lf 15454257 19530062))) (.lf 25381809 32066789)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p9 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12922253 16316629) (.lf 15386497 19442012)) (.spT (.lf 12884395 16280708) (.lf 15341419 19396934))) (.lf 25300477 31947413)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p10 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12846696 16216039) (.lf 15296531 19323147)) (.spT (.lf 12802722 16159355) (.lf 15244171 19255827))) (.lf 25110478 31781146)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p11 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12761788 16101486) (.lf 15195431 19188058)) (.spT (.lf 12677669 15989020) (.lf 15165810 19128817))) (.lf 25066805 31671888)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p12 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12640570 15920969) (.lf 15121430 19051577)) (.spT (.lf 12609770 15877013) (.lf 15084584 18999994))) (.lf 24944731 31464990)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p13 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12572833 15825217) (.lf 15040398 18939049)) (.spT (.lf 12542152 15774092) (.lf 15003696 18880326))) (.lf 24847386 31304019)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p14 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12511710 15721363) (.lf 14967279 18820057)) (.spT (.lf 12475037 15671951) (.lf 14923409 18761563))) (.lf 24750749 31183043)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_55_p15 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12438631 15624284) (.lf 14879858 18704880)) (.spT (.lf 12408219 15508348) (.lf 14843477 18639394))) (.lf 24668854 31036781)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_55 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13999083 17565200) (.lf 16439290 20583350)) (.spT (.lf 13826738 17311735) (.lf 16463465 20655877))) (.lf 26692302 33511119)) (.spT (.spC (.spT (.lf 13773375 17277154) (.lf 16324000 20465435)) (.spT (.lf 13759937 17224524) (.lf 16308074 20473398))) (.lf 26427443 33153481))) (.spC (.spT (.spC (.spT (.lf 13729353 17227309) (.lf 16196840 20327486)) (.spT (.lf 13589544 17048613) (.lf 16181038 20335386))) (.lf 26221580 32916695)) (.spT (.spC (.spT (.lf 13579693 17018628) (.lf 16094451 20224945)) (.spT (.lf 13520046 17008902) (.lf 16023758 20138542))) (.lf 26151031 32921376)))) (.spC (.spC (.spT (.spC (.spT (.lf 13474009 16907295) (.lf 15969196 20088658)) (.spT (.lf 13385435 16835656) (.lf 15938006 20073063))) (.lf 25960180 32700228)) (.spT (.spC (.spT (.lf 13352625 16768899) (.lf 15825333 19921602)) (.spT (.lf 13290807 16737930) (.lf 15825333 19952451))) (.lf 25808513 32540907))) (.spC (.spT (.spC (.spT (.lf 13213076 16634571) (.lf 15732779 19830292)) (.spT (.lf 13168112 16591907) (.lf 15679240 19776753))) (.lf 25675948 32397575)) (.spT (.spC (.spT (.lf 13103726 16507971) (.lf 15602577 19677245)) (.spT (.lf 13059026 16465558) (.lf 15549351 19624020))) (.lf 25525503 32239324))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13017260 16411944) (.lf 15499621 19560305)) (.spT (.lf 12979161 16390916) (.lf 15454257 19530062))) (.lf 25381809 32066789)) (.spT (.spC (.spT (.lf 12922253 16316629) (.lf 15386497 19442012)) (.spT (.lf 12884395 16280708) (.lf 15341419 19396934))) (.lf 25300477 31947413))) (.spC (.spT (.spC (.spT (.lf 12846696 16216039) (.lf 15296531 19323147)) (.spT (.lf 12802722 16159355) (.lf 15244171 19255827))) (.lf 25110478 31781146)) (.spT (.spC (.spT (.lf 12761788 16101486) (.lf 15195431 19188058)) (.spT (.lf 12677669 15989020) (.lf 15165810 19128817))) (.lf 25066805 31671888)))) (.spC (.spC (.spT (.spC (.spT (.lf 12640570 15920969) (.lf 15121430 19051577)) (.spT (.lf 12609770 15877013) (.lf 15084584 18999994))) (.lf 24944731 31464990)) (.spT (.spC (.spT (.lf 12572833 15825217) (.lf 15040398 18939049)) (.spT (.lf 12542152 15774092) (.lf 15003696 18880326))) (.lf 24847386 31304019))) (.spC (.spT (.spC (.spT (.lf 12511710 15721363) (.lf 14967279 18820057)) (.spT (.lf 12475037 15671951) (.lf 14923409 18761563))) (.lf 24750749 31183043)) (.spT (.spC (.spT (.lf 12438631 15624284) (.lf 14879858 18704880)) (.spT (.lf 12408219 15508348) (.lf 14843477 18639394))) (.lf 24668854 31036781)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p0 c4_B4_sub_55_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p2 c4_B4_sub_55_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p4 c4_B4_sub_55_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p6 c4_B4_sub_55_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p8 c4_B4_sub_55_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p10 c4_B4_sub_55_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p12 c4_B4_sub_55_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B4_sub_55_p14 c4_B4_sub_55_p15))))

private theorem c4_B4_sub_56_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12380640 15464329) (.lf 14810485 18588416)) (.spT (.lf 12350429 15414127) (.lf 14774345 18530591))) (.lf 24569562 30877966)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12306320 15372630) (.lf 14721579 18477963)) (.spT (.lf 12282308 15321240) (.lf 14692854 18420513))) (.lf 24512027 30767490)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12252388 15274443) (.lf 14657063 18366167)) (.spT (.lf 12114196 15223277) (.lf 14628464 18308969))) (.lf 24442737 30616135)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12086304 15181378) (.lf 14594782 18259965)) (.spT (.lf 12051067 15133619) (.lf 14552232 18203231))) (.lf 24333177 30483881)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12017915 15086514) (.lf 14512200 18147681)) (.spT (.lf 11988618 15044447) (.lf 14476821 18098151))) (.lf 24290351 30378060)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11968936 15003377) (.lf 14453055 18052068)) (.spT (.lf 11933973 14955990) (.lf 14410835 17995776))) (.lf 24219257 30246725)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11966847 14907955) (.lf 14382689 17941803)) (.spT (.lf 11875838 14867762) (.lf 14340634 17892739))) (.lf 24124835 30109944)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11852665 14771030) (.lf 14312652 17846014)) (.spT (.lf 11829538 14721176) (.lf 14284725 17790160))) (.lf 24030781 29973698)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p8 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11801754 14684132) (.lf 14251175 17745907)) (.spT (.lf 11772955 14642917) (.lf 14216399 17697221))) (.lf 23976526 29878591)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p9 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11750017 14603610) (.lf 14188700 17651964)) (.spT (.lf 11721302 14562516) (.lf 14154026 17603420))) (.lf 23943599 29786351)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p10 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11696313 14519038) (.lf 14123849 17553459)) (.spT (.lf 11662046 14486549) (.lf 14082471 17512080))) (.lf 23836313 29675503)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p11 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11642829 14442808) (.lf 14059266 17463353)) (.spT (.lf 11620134 14400735) (.lf 14031860 17415393))) (.lf 23780310 29540806)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p12 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11597646 14359752) (.lf 14004705 17368576)) (.spT (.lf 11520417 14324634) (.lf 13977379 17327586))) (.lf 23711134 29431391)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p13 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11492346 14237412) (.lf 13943321 17287513)) (.spT (.lf 11464275 14197181) (.lf 13909263 17239832))) (.lf 23641803 29321868)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p14 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11441917 14163162) (.lf 13882136 17199879)) (.spT (.spC (.lf 11419525 14121563) (.lf 11419525 14121563)) (.lf 13854969 17152337))) (.lf 23572607 29212595)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_56_p15 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11398363 14091566) (.lf 11398363 14091566)) (.lf 13829294 17116724)) (.spT (.spC (.lf 11376166 14050327) (.lf 11365056 14050327)) (.lf 13802362 17069594))) (.lf 23565151 29173744)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_56 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12380640 15464329) (.lf 14810485 18588416)) (.spT (.lf 12350429 15414127) (.lf 14774345 18530591))) (.lf 24569562 30877966)) (.spT (.spC (.spT (.lf 12306320 15372630) (.lf 14721579 18477963)) (.spT (.lf 12282308 15321240) (.lf 14692854 18420513))) (.lf 24512027 30767490))) (.spC (.spT (.spC (.spT (.lf 12252388 15274443) (.lf 14657063 18366167)) (.spT (.lf 12114196 15223277) (.lf 14628464 18308969))) (.lf 24442737 30616135)) (.spT (.spC (.spT (.lf 12086304 15181378) (.lf 14594782 18259965)) (.spT (.lf 12051067 15133619) (.lf 14552232 18203231))) (.lf 24333177 30483881)))) (.spC (.spC (.spT (.spC (.spT (.lf 12017915 15086514) (.lf 14512200 18147681)) (.spT (.lf 11988618 15044447) (.lf 14476821 18098151))) (.lf 24290351 30378060)) (.spT (.spC (.spT (.lf 11968936 15003377) (.lf 14453055 18052068)) (.spT (.lf 11933973 14955990) (.lf 14410835 17995776))) (.lf 24219257 30246725))) (.spC (.spT (.spC (.spT (.lf 11966847 14907955) (.lf 14382689 17941803)) (.spT (.lf 11875838 14867762) (.lf 14340634 17892739))) (.lf 24124835 30109944)) (.spT (.spC (.spT (.lf 11852665 14771030) (.lf 14312652 17846014)) (.spT (.lf 11829538 14721176) (.lf 14284725 17790160))) (.lf 24030781 29973698))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11801754 14684132) (.lf 14251175 17745907)) (.spT (.lf 11772955 14642917) (.lf 14216399 17697221))) (.lf 23976526 29878591)) (.spT (.spC (.spT (.lf 11750017 14603610) (.lf 14188700 17651964)) (.spT (.lf 11721302 14562516) (.lf 14154026 17603420))) (.lf 23943599 29786351))) (.spC (.spT (.spC (.spT (.lf 11696313 14519038) (.lf 14123849 17553459)) (.spT (.lf 11662046 14486549) (.lf 14082471 17512080))) (.lf 23836313 29675503)) (.spT (.spC (.spT (.lf 11642829 14442808) (.lf 14059266 17463353)) (.spT (.lf 11620134 14400735) (.lf 14031860 17415393))) (.lf 23780310 29540806)))) (.spC (.spC (.spT (.spC (.spT (.lf 11597646 14359752) (.lf 14004705 17368576)) (.spT (.lf 11520417 14324634) (.lf 13977379 17327586))) (.lf 23711134 29431391)) (.spT (.spC (.spT (.lf 11492346 14237412) (.lf 13943321 17287513)) (.spT (.lf 11464275 14197181) (.lf 13909263 17239832))) (.lf 23641803 29321868))) (.spC (.spT (.spC (.spT (.lf 11441917 14163162) (.lf 13882136 17199879)) (.spT (.spC (.lf 11419525 14121563) (.lf 11419525 14121563)) (.lf 13854969 17152337))) (.lf 23572607 29212595)) (.spT (.spC (.spT (.spC (.lf 11398363 14091566) (.lf 11398363 14091566)) (.lf 13829294 17116724)) (.spT (.spC (.lf 11376166 14050327) (.lf 11365056 14050327)) (.lf 13802362 17069594))) (.lf 23565151 29173744)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p0 c4_B4_sub_56_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p2 c4_B4_sub_56_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p4 c4_B4_sub_56_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p6 c4_B4_sub_56_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p8 c4_B4_sub_56_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p10 c4_B4_sub_56_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p12 c4_B4_sub_56_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B4_sub_56_p14 c4_B4_sub_56_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13999083 17565200) (.lf 16439290 20583350)) (.spT (.lf 13826738 17311735) (.lf 16463465 20655877))) (.lf 26692302 33511119)) (.spT (.spC (.spT (.lf 13773375 17277154) (.lf 16324000 20465435)) (.spT (.lf 13759937 17224524) (.lf 16308074 20473398))) (.lf 26427443 33153481))) (.spC (.spT (.spC (.spT (.lf 13729353 17227309) (.lf 16196840 20327486)) (.spT (.lf 13589544 17048613) (.lf 16181038 20335386))) (.lf 26221580 32916695)) (.spT (.spC (.spT (.lf 13579693 17018628) (.lf 16094451 20224945)) (.spT (.lf 13520046 17008902) (.lf 16023758 20138542))) (.lf 26151031 32921376)))) (.spC (.spC (.spT (.spC (.spT (.lf 13474009 16907295) (.lf 15969196 20088658)) (.spT (.lf 13385435 16835656) (.lf 15938006 20073063))) (.lf 25960180 32700228)) (.spT (.spC (.spT (.lf 13352625 16768899) (.lf 15825333 19921602)) (.spT (.lf 13290807 16737930) (.lf 15825333 19952451))) (.lf 25808513 32540907))) (.spC (.spT (.spC (.spT (.lf 13213076 16634571) (.lf 15732779 19830292)) (.spT (.lf 13168112 16591907) (.lf 15679240 19776753))) (.lf 25675948 32397575)) (.spT (.spC (.spT (.lf 13103726 16507971) (.lf 15602577 19677245)) (.spT (.lf 13059026 16465558) (.lf 15549351 19624020))) (.lf 25525503 32239324))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13017260 16411944) (.lf 15499621 19560305)) (.spT (.lf 12979161 16390916) (.lf 15454257 19530062))) (.lf 25381809 32066789)) (.spT (.spC (.spT (.lf 12922253 16316629) (.lf 15386497 19442012)) (.spT (.lf 12884395 16280708) (.lf 15341419 19396934))) (.lf 25300477 31947413))) (.spC (.spT (.spC (.spT (.lf 12846696 16216039) (.lf 15296531 19323147)) (.spT (.lf 12802722 16159355) (.lf 15244171 19255827))) (.lf 25110478 31781146)) (.spT (.spC (.spT (.lf 12761788 16101486) (.lf 15195431 19188058)) (.spT (.lf 12677669 15989020) (.lf 15165810 19128817))) (.lf 25066805 31671888)))) (.spC (.spC (.spT (.spC (.spT (.lf 12640570 15920969) (.lf 15121430 19051577)) (.spT (.lf 12609770 15877013) (.lf 15084584 18999994))) (.lf 24944731 31464990)) (.spT (.spC (.spT (.lf 12572833 15825217) (.lf 15040398 18939049)) (.spT (.lf 12542152 15774092) (.lf 15003696 18880326))) (.lf 24847386 31304019))) (.spC (.spT (.spC (.spT (.lf 12511710 15721363) (.lf 14967279 18820057)) (.spT (.lf 12475037 15671951) (.lf 14923409 18761563))) (.lf 24750749 31183043)) (.spT (.spC (.spT (.lf 12438631 15624284) (.lf 14879858 18704880)) (.spT (.lf 12408219 15508348) (.lf 14843477 18639394))) (.lf 24668854 31036781)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12380640 15464329) (.lf 14810485 18588416)) (.spT (.lf 12350429 15414127) (.lf 14774345 18530591))) (.lf 24569562 30877966)) (.spT (.spC (.spT (.lf 12306320 15372630) (.lf 14721579 18477963)) (.spT (.lf 12282308 15321240) (.lf 14692854 18420513))) (.lf 24512027 30767490))) (.spC (.spT (.spC (.spT (.lf 12252388 15274443) (.lf 14657063 18366167)) (.spT (.lf 12114196 15223277) (.lf 14628464 18308969))) (.lf 24442737 30616135)) (.spT (.spC (.spT (.lf 12086304 15181378) (.lf 14594782 18259965)) (.spT (.lf 12051067 15133619) (.lf 14552232 18203231))) (.lf 24333177 30483881)))) (.spC (.spC (.spT (.spC (.spT (.lf 12017915 15086514) (.lf 14512200 18147681)) (.spT (.lf 11988618 15044447) (.lf 14476821 18098151))) (.lf 24290351 30378060)) (.spT (.spC (.spT (.lf 11968936 15003377) (.lf 14453055 18052068)) (.spT (.lf 11933973 14955990) (.lf 14410835 17995776))) (.lf 24219257 30246725))) (.spC (.spT (.spC (.spT (.lf 11966847 14907955) (.lf 14382689 17941803)) (.spT (.lf 11875838 14867762) (.lf 14340634 17892739))) (.lf 24124835 30109944)) (.spT (.spC (.spT (.lf 11852665 14771030) (.lf 14312652 17846014)) (.spT (.lf 11829538 14721176) (.lf 14284725 17790160))) (.lf 24030781 29973698))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11801754 14684132) (.lf 14251175 17745907)) (.spT (.lf 11772955 14642917) (.lf 14216399 17697221))) (.lf 23976526 29878591)) (.spT (.spC (.spT (.lf 11750017 14603610) (.lf 14188700 17651964)) (.spT (.lf 11721302 14562516) (.lf 14154026 17603420))) (.lf 23943599 29786351))) (.spC (.spT (.spC (.spT (.lf 11696313 14519038) (.lf 14123849 17553459)) (.spT (.lf 11662046 14486549) (.lf 14082471 17512080))) (.lf 23836313 29675503)) (.spT (.spC (.spT (.lf 11642829 14442808) (.lf 14059266 17463353)) (.spT (.lf 11620134 14400735) (.lf 14031860 17415393))) (.lf 23780310 29540806)))) (.spC (.spC (.spT (.spC (.spT (.lf 11597646 14359752) (.lf 14004705 17368576)) (.spT (.lf 11520417 14324634) (.lf 13977379 17327586))) (.lf 23711134 29431391)) (.spT (.spC (.spT (.lf 11492346 14237412) (.lf 13943321 17287513)) (.spT (.lf 11464275 14197181) (.lf 13909263 17239832))) (.lf 23641803 29321868))) (.spC (.spT (.spC (.spT (.lf 11441917 14163162) (.lf 13882136 17199879)) (.spT (.spC (.lf 11419525 14121563) (.lf 11419525 14121563)) (.lf 13854969 17152337))) (.lf 23572607 29212595)) (.spT (.spC (.spT (.spC (.lf 11398363 14091566) (.lf 11398363 14091566)) (.lf 13829294 17116724)) (.spT (.spC (.lf 11376166 14050327) (.lf 11365056 14050327)) (.lf 13802362 17069594))) (.lf 23565151 29173744)))))) = true) :=
  ⟨c4_B4_sub_55, c4_B4_sub_56⟩
