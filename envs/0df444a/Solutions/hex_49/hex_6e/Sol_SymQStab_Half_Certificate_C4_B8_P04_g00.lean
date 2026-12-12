-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:13.439451+00:00
-- url     : https://prove2.me/submissions/250183dc-5e78-4511-b082-66e9e583fb1a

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_104_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16759666 17164280) (.lf 19457934 19938556)) (.spT (.lf 16759666 17183338) (.lf 19457934 19919610))) (.lf 30265708 30978234)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16767853 17173992) (.lf 19467440 19911601)) (.spT (.lf 16767853 17135970) (.lf 19467440 19911601))) (.lf 30280494 30956672)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16768845 17154837) (.lf 19468591 19892608)) (.spT (.lf 16768845 17107306) (.lf 19468591 19883102))) (.lf 30295264 30922987)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16777037 17136039) (.lf 19478102 19875147)) (.spT (.lf 16777037 17117017) (.lf 19478102 19856125))) (.lf 30261490 30852831)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16785205 17107782) (.lf 19487585 19848223)) (.spT (.lf 16785205 17098266) (.lf 19487585 19838708))) (.lf 30276223 30831251)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16793405 17088970) (.lf 19497105 19830750)) (.spT (.lf 16801605 17078111) (.lf 19506625 19821230))) (.lf 30291014 30809624)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16801613 17067451) (.lf 19506635 19810572)) (.spT (.lf 16809821 17056582) (.lf 19516164 19801043))) (.lf 30320624 30790648)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16809817 17039102) (.lf 19516159 19783561)) (.spT (.lf 16818029 17037761) (.lf 19525693 19783561))) (.lf 30335429 30720306)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p8 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16817925 17021514) (.lf 19525573 19767298)) (.spT (.lf 16826141 17010634) (.lf 19535111 19757759))) (.lf 30350061 30698756)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p9 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16834357 17020430) (.lf 19544650 19749810)) (.spT (.lf 16834357 16991800) (.lf 19544650 19740266))) (.lf 30364880 30677063)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p10 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16842577 16998925) (.lf 19554193 19729638)) (.spT (.lf 16850805 16988038) (.lf 19563746 19720085))) (.lf 30394548 30658014)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p11 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16869910 16980073) (.lf 19563746 19712120)) (.spT (.lf 16859036 16969181) (.lf 19573303 19702563))) (.lf 30409396 30636278)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p12 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16867293 16959824) (.lf 19582888 19694544)) (.spT (.lf 16867293 16950262) (.lf 19582888 19684982))) (.lf 30424288 30614490)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p13 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16875529 16958465) (.lf 19592450 19675387)) (.spT (.lf 16883773 16937995) (.lf 19602022 19675387))) (.lf 30454014 30595404)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p14 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16892025 16947834) (.lf 19611602 19667412)) (.spT (.lf 16900273 16936931) (.lf 19621178 19657836))) (.lf 30468898 30524708)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_104_p15 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16900273 16928970) (.lf 19621178 19649875)) (.spT (.lf 16908529 16918055) (.lf 19630764 19640290))) (.lf 30498668 30517780)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_104 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16759666 17164280) (.lf 19457934 19938556)) (.spT (.lf 16759666 17183338) (.lf 19457934 19919610))) (.lf 30265708 30978234)) (.spT (.spC (.spT (.lf 16767853 17173992) (.lf 19467440 19911601)) (.spT (.lf 16767853 17135970) (.lf 19467440 19911601))) (.lf 30280494 30956672))) (.spC (.spT (.spC (.spT (.lf 16768845 17154837) (.lf 19468591 19892608)) (.spT (.lf 16768845 17107306) (.lf 19468591 19883102))) (.lf 30295264 30922987)) (.spT (.spC (.spT (.lf 16777037 17136039) (.lf 19478102 19875147)) (.spT (.lf 16777037 17117017) (.lf 19478102 19856125))) (.lf 30261490 30852831)))) (.spC (.spC (.spT (.spC (.spT (.lf 16785205 17107782) (.lf 19487585 19848223)) (.spT (.lf 16785205 17098266) (.lf 19487585 19838708))) (.lf 30276223 30831251)) (.spT (.spC (.spT (.lf 16793405 17088970) (.lf 19497105 19830750)) (.spT (.lf 16801605 17078111) (.lf 19506625 19821230))) (.lf 30291014 30809624))) (.spC (.spT (.spC (.spT (.lf 16801613 17067451) (.lf 19506635 19810572)) (.spT (.lf 16809821 17056582) (.lf 19516164 19801043))) (.lf 30320624 30790648)) (.spT (.spC (.spT (.lf 16809817 17039102) (.lf 19516159 19783561)) (.spT (.lf 16818029 17037761) (.lf 19525693 19783561))) (.lf 30335429 30720306))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16817925 17021514) (.lf 19525573 19767298)) (.spT (.lf 16826141 17010634) (.lf 19535111 19757759))) (.lf 30350061 30698756)) (.spT (.spC (.spT (.lf 16834357 17020430) (.lf 19544650 19749810)) (.spT (.lf 16834357 16991800) (.lf 19544650 19740266))) (.lf 30364880 30677063))) (.spC (.spT (.spC (.spT (.lf 16842577 16998925) (.lf 19554193 19729638)) (.spT (.lf 16850805 16988038) (.lf 19563746 19720085))) (.lf 30394548 30658014)) (.spT (.spC (.spT (.lf 16869910 16980073) (.lf 19563746 19712120)) (.spT (.lf 16859036 16969181) (.lf 19573303 19702563))) (.lf 30409396 30636278)))) (.spC (.spC (.spT (.spC (.spT (.lf 16867293 16959824) (.lf 19582888 19694544)) (.spT (.lf 16867293 16950262) (.lf 19582888 19684982))) (.lf 30424288 30614490)) (.spT (.spC (.spT (.lf 16875529 16958465) (.lf 19592450 19675387)) (.spT (.lf 16883773 16937995) (.lf 19602022 19675387))) (.lf 30454014 30595404))) (.spC (.spT (.spC (.spT (.lf 16892025 16947834) (.lf 19611602 19667412)) (.spT (.lf 16900273 16936931) (.lf 19621178 19657836))) (.lf 30468898 30524708)) (.spT (.spC (.spT (.lf 16900273 16928970) (.lf 19621178 19649875)) (.spT (.lf 16908529 16918055) (.lf 19630764 19640290))) (.lf 30498668 30517780)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p0 c4_B8_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p2 c4_B8_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p4 c4_B8_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p6 c4_B8_sub_104_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p8 c4_B8_sub_104_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p10 c4_B8_sub_104_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p12 c4_B8_sub_104_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B8_sub_104_p14 c4_B8_sub_104_p15))))

private theorem c4_B8_sub_105_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41269134 45735691) (.lf 46747338 51761715)) (.spT (.lf 41248983 45624504) (.lf 46724512 51647585))) (.spC (.spT (.lf 41208721 45493561) (.lf 46678905 51510764)) (.spT (.lf 41188609 45382591) (.lf 46656123 51396857)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41148464 45274835) (.lf 46610650 51283239)) (.spT (.lf 41148464 45252076) (.lf 46610650 51169444))) (.spC (.spT (.lf 41179150 45124336) (.lf 46542439 51033045)) (.spT (.lf 41088247 45010707) (.lf 46542439 50919416)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41048141 44902823) (.lf 46497009 50805763)) (.spT (.lf 41118868 44792187) (.lf 46474306 50692245))) (.spC (.spT (.lf 41078723 44684474) (.lf 46428932 50578772)) (.spT (.lf 41078723 44593792) (.lf 46428932 50488090)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41058684 44573953) (.lf 46406283 50374738)) (.spT (.lf 40968047 44392678) (.lf 46406283 50284101))) (.spC (.spT (.lf 41018588 44375717) (.lf 46360965 50170837)) (.spT (.lf 40998569 44265414) (.lf 46338339 50057707)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40978892 44178768) (.lf 46316098 49968280)) (.spT (.lf 40978892 44088351) (.lf 46316098 49877863))) (.spC (.spT (.lf 40958892 43978156) (.lf 46293494 49764842)) (.spT (.lf 40938893 43890564) (.lf 46270890 49674425)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40938893 43800213) (.lf 46270890 49584074)) (.spT (.lf 40893706 43755027) (.lf 46270890 49493702))) (.spC (.spT (.lf 40918913 43712685) (.lf 46248307 49403395)) (.spT (.lf 40918913 43622357) (.lf 46248307 49313066)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40898923 43534631) (.lf 46225714 49222561)) (.spT (.lf 40898923 43444347) (.lf 46225714 49132276))) (.spC (.spT (.lf 40878963 43356904) (.lf 46203154 49042058)) (.spT (.lf 40878963 43266664) (.lf 46203154 48951817)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_105_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40878963 43198983) (.lf 46203154 48884137)) (.spT (.lf 40878963 43108743) (.lf 46203154 48793896))) (.spC (.spT (.lf 40878963 43041062) (.lf 46203154 48726216)) (.spT (.lf 40878963 43041062) (.lf 46203154 48635976)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_105 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41269134 45735691) (.lf 46747338 51761715)) (.spT (.lf 41248983 45624504) (.lf 46724512 51647585))) (.spC (.spT (.lf 41208721 45493561) (.lf 46678905 51510764)) (.spT (.lf 41188609 45382591) (.lf 46656123 51396857)))) (.spC (.spC (.spT (.lf 41148464 45274835) (.lf 46610650 51283239)) (.spT (.lf 41148464 45252076) (.lf 46610650 51169444))) (.spC (.spT (.lf 41179150 45124336) (.lf 46542439 51033045)) (.spT (.lf 41088247 45010707) (.lf 46542439 50919416))))) (.spC (.spC (.spC (.spT (.lf 41048141 44902823) (.lf 46497009 50805763)) (.spT (.lf 41118868 44792187) (.lf 46474306 50692245))) (.spC (.spT (.lf 41078723 44684474) (.lf 46428932 50578772)) (.spT (.lf 41078723 44593792) (.lf 46428932 50488090)))) (.spC (.spC (.spT (.lf 41058684 44573953) (.lf 46406283 50374738)) (.spT (.lf 40968047 44392678) (.lf 46406283 50284101))) (.spC (.spT (.lf 41018588 44375717) (.lf 46360965 50170837)) (.spT (.lf 40998569 44265414) (.lf 46338339 50057707)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40978892 44178768) (.lf 46316098 49968280)) (.spT (.lf 40978892 44088351) (.lf 46316098 49877863))) (.spC (.spT (.lf 40958892 43978156) (.lf 46293494 49764842)) (.spT (.lf 40938893 43890564) (.lf 46270890 49674425)))) (.spC (.spC (.spT (.lf 40938893 43800213) (.lf 46270890 49584074)) (.spT (.lf 40893706 43755027) (.lf 46270890 49493702))) (.spC (.spT (.lf 40918913 43712685) (.lf 46248307 49403395)) (.spT (.lf 40918913 43622357) (.lf 46248307 49313066))))) (.spC (.spC (.spC (.spT (.lf 40898923 43534631) (.lf 46225714 49222561)) (.spT (.lf 40898923 43444347) (.lf 46225714 49132276))) (.spC (.spT (.lf 40878963 43356904) (.lf 46203154 49042058)) (.spT (.lf 40878963 43266664) (.lf 46203154 48951817)))) (.spC (.spC (.spT (.lf 40878963 43198983) (.lf 46203154 48884137)) (.spT (.lf 40878963 43108743) (.lf 46203154 48793896))) (.spC (.spT (.lf 40878963 43041062) (.lf 46203154 48726216)) (.spT (.lf 40878963 43041062) (.lf 46203154 48635976))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B8_sub_105_p0 c4_B8_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B8_sub_105_p2 c4_B8_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B8_sub_105_p4 c4_B8_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B8_sub_105_p6 c4_B8_sub_105_p7)))

private theorem c4_B8_sub_106_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40878963 42977450) (.lf 46203154 48572363)) (.spT (.lf 40878963 42887209) (.lf 46203154 48482123))) (.spC (.spT (.lf 40878963 42819529) (.lf 46203154 48414442)) (.spT (.lf 40878963 42751849) (.lf 46203154 48346762)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40898923 42681491) (.lf 46225714 48279136)) (.spT (.lf 40898923 42613778) (.lf 46225714 48211423))) (.spC (.spT (.lf 40898923 42523493) (.lf 46225714 48121138)) (.spT (.lf 40873729 42475618) (.lf 46248285 48075996)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40918883 42407850) (.lf 46248274 48008227)) (.spT (.lf 40848491 42337369) (.lf 46270857 47940481))) (.spC (.spT (.lf 40938883 42359883) (.lf 46270879 47872624)) (.spT (.lf 40958873 42289411) (.lf 46293472 47804844)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40958843 42221636) (.lf 46293439 47737065)) (.spT (.lf 40978843 42173734) (.lf 46316043 47691856))) (.spC (.spT (.lf 40998881 42103157) (.lf 46338691 47623977)) (.spT (.lf 41018900 42055208) (.lf 46361318 47578725)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41018608 41987941) (.lf 46360987 47511418)) (.spT (.lf 41038646 41939946) (.lf 46383635 47466122))) (.spC (.spT (.lf 41058665 41959965) (.lf 46406261 47398199)) (.spT (.lf 41078723 41911968) (.lf 46428932 47352858)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41098800 41863990) (.lf 46451624 47307540)) (.spT (.lf 41118878 41815945) (.lf 46474317 47262154))) (.spC (.spT (.lf 41159033 41765264) (.lf 46519702 47216792)) (.spT (.lf 41179130 41717173) (.lf 46542417 47171362)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41198953 41669339) (.lf 46564821 47126154)) (.spT (.lf 41219070 41598464) (.lf 46587558 47057944))) (.spC (.spT (.lf 41239187 41550259) (.lf 46610295 47012403)) (.spT (.lf 41279499 41522139) (.lf 46655857 46989622)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_106_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41299714 41473788) (.lf 46678705 46943948)) (.spT (.lf 41294436 41468465) (.lf 46724312 46898341))) (.spC (.spT (.lf 41360270 41465789) (.lf 46747149 46852668)) (.spT (.lf 41400681 41437689) (.lf 46792823 46829831)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_106 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40878963 42977450) (.lf 46203154 48572363)) (.spT (.lf 40878963 42887209) (.lf 46203154 48482123))) (.spC (.spT (.lf 40878963 42819529) (.lf 46203154 48414442)) (.spT (.lf 40878963 42751849) (.lf 46203154 48346762)))) (.spC (.spC (.spT (.lf 40898923 42681491) (.lf 46225714 48279136)) (.spT (.lf 40898923 42613778) (.lf 46225714 48211423))) (.spC (.spT (.lf 40898923 42523493) (.lf 46225714 48121138)) (.spT (.lf 40873729 42475618) (.lf 46248285 48075996))))) (.spC (.spC (.spC (.spT (.lf 40918883 42407850) (.lf 46248274 48008227)) (.spT (.lf 40848491 42337369) (.lf 46270857 47940481))) (.spC (.spT (.lf 40938883 42359883) (.lf 46270879 47872624)) (.spT (.lf 40958873 42289411) (.lf 46293472 47804844)))) (.spC (.spC (.spT (.lf 40958843 42221636) (.lf 46293439 47737065)) (.spT (.lf 40978843 42173734) (.lf 46316043 47691856))) (.spC (.spT (.lf 40998881 42103157) (.lf 46338691 47623977)) (.spT (.lf 41018900 42055208) (.lf 46361318 47578725)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41018608 41987941) (.lf 46360987 47511418)) (.spT (.lf 41038646 41939946) (.lf 46383635 47466122))) (.spC (.spT (.lf 41058665 41959965) (.lf 46406261 47398199)) (.spT (.lf 41078723 41911968) (.lf 46428932 47352858)))) (.spC (.spC (.spT (.lf 41098800 41863990) (.lf 46451624 47307540)) (.spT (.lf 41118878 41815945) (.lf 46474317 47262154))) (.spC (.spT (.lf 41159033 41765264) (.lf 46519702 47216792)) (.spT (.lf 41179130 41717173) (.lf 46542417 47171362))))) (.spC (.spC (.spC (.spT (.lf 41198953 41669339) (.lf 46564821 47126154)) (.spT (.lf 41219070 41598464) (.lf 46587558 47057944))) (.spC (.spT (.lf 41239187 41550259) (.lf 46610295 47012403)) (.spT (.lf 41279499 41522139) (.lf 46655857 46989622)))) (.spC (.spC (.spT (.lf 41299714 41473788) (.lf 46678705 46943948)) (.spT (.lf 41294436 41468465) (.lf 46724312 46898341))) (.spC (.spT (.lf 41360270 41465789) (.lf 46747149 46852668)) (.spT (.lf 41400681 41437689) (.lf 46792823 46829831))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B8_sub_106_p0 c4_B8_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B8_sub_106_p2 c4_B8_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B8_sub_106_p4 c4_B8_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B8_sub_106_p6 c4_B8_sub_106_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16759666 17164280) (.lf 19457934 19938556)) (.spT (.lf 16759666 17183338) (.lf 19457934 19919610))) (.lf 30265708 30978234)) (.spT (.spC (.spT (.lf 16767853 17173992) (.lf 19467440 19911601)) (.spT (.lf 16767853 17135970) (.lf 19467440 19911601))) (.lf 30280494 30956672))) (.spC (.spT (.spC (.spT (.lf 16768845 17154837) (.lf 19468591 19892608)) (.spT (.lf 16768845 17107306) (.lf 19468591 19883102))) (.lf 30295264 30922987)) (.spT (.spC (.spT (.lf 16777037 17136039) (.lf 19478102 19875147)) (.spT (.lf 16777037 17117017) (.lf 19478102 19856125))) (.lf 30261490 30852831)))) (.spC (.spC (.spT (.spC (.spT (.lf 16785205 17107782) (.lf 19487585 19848223)) (.spT (.lf 16785205 17098266) (.lf 19487585 19838708))) (.lf 30276223 30831251)) (.spT (.spC (.spT (.lf 16793405 17088970) (.lf 19497105 19830750)) (.spT (.lf 16801605 17078111) (.lf 19506625 19821230))) (.lf 30291014 30809624))) (.spC (.spT (.spC (.spT (.lf 16801613 17067451) (.lf 19506635 19810572)) (.spT (.lf 16809821 17056582) (.lf 19516164 19801043))) (.lf 30320624 30790648)) (.spT (.spC (.spT (.lf 16809817 17039102) (.lf 19516159 19783561)) (.spT (.lf 16818029 17037761) (.lf 19525693 19783561))) (.lf 30335429 30720306))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16817925 17021514) (.lf 19525573 19767298)) (.spT (.lf 16826141 17010634) (.lf 19535111 19757759))) (.lf 30350061 30698756)) (.spT (.spC (.spT (.lf 16834357 17020430) (.lf 19544650 19749810)) (.spT (.lf 16834357 16991800) (.lf 19544650 19740266))) (.lf 30364880 30677063))) (.spC (.spT (.spC (.spT (.lf 16842577 16998925) (.lf 19554193 19729638)) (.spT (.lf 16850805 16988038) (.lf 19563746 19720085))) (.lf 30394548 30658014)) (.spT (.spC (.spT (.lf 16869910 16980073) (.lf 19563746 19712120)) (.spT (.lf 16859036 16969181) (.lf 19573303 19702563))) (.lf 30409396 30636278)))) (.spC (.spC (.spT (.spC (.spT (.lf 16867293 16959824) (.lf 19582888 19694544)) (.spT (.lf 16867293 16950262) (.lf 19582888 19684982))) (.lf 30424288 30614490)) (.spT (.spC (.spT (.lf 16875529 16958465) (.lf 19592450 19675387)) (.spT (.lf 16883773 16937995) (.lf 19602022 19675387))) (.lf 30454014 30595404))) (.spC (.spT (.spC (.spT (.lf 16892025 16947834) (.lf 19611602 19667412)) (.spT (.lf 16900273 16936931) (.lf 19621178 19657836))) (.lf 30468898 30524708)) (.spT (.spC (.spT (.lf 16900273 16928970) (.lf 19621178 19649875)) (.spT (.lf 16908529 16918055) (.lf 19630764 19640290))) (.lf 30498668 30517780)))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41269134 45735691) (.lf 46747338 51761715)) (.spT (.lf 41248983 45624504) (.lf 46724512 51647585))) (.spC (.spT (.lf 41208721 45493561) (.lf 46678905 51510764)) (.spT (.lf 41188609 45382591) (.lf 46656123 51396857)))) (.spC (.spC (.spT (.lf 41148464 45274835) (.lf 46610650 51283239)) (.spT (.lf 41148464 45252076) (.lf 46610650 51169444))) (.spC (.spT (.lf 41179150 45124336) (.lf 46542439 51033045)) (.spT (.lf 41088247 45010707) (.lf 46542439 50919416))))) (.spC (.spC (.spC (.spT (.lf 41048141 44902823) (.lf 46497009 50805763)) (.spT (.lf 41118868 44792187) (.lf 46474306 50692245))) (.spC (.spT (.lf 41078723 44684474) (.lf 46428932 50578772)) (.spT (.lf 41078723 44593792) (.lf 46428932 50488090)))) (.spC (.spC (.spT (.lf 41058684 44573953) (.lf 46406283 50374738)) (.spT (.lf 40968047 44392678) (.lf 46406283 50284101))) (.spC (.spT (.lf 41018588 44375717) (.lf 46360965 50170837)) (.spT (.lf 40998569 44265414) (.lf 46338339 50057707)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40978892 44178768) (.lf 46316098 49968280)) (.spT (.lf 40978892 44088351) (.lf 46316098 49877863))) (.spC (.spT (.lf 40958892 43978156) (.lf 46293494 49764842)) (.spT (.lf 40938893 43890564) (.lf 46270890 49674425)))) (.spC (.spC (.spT (.lf 40938893 43800213) (.lf 46270890 49584074)) (.spT (.lf 40893706 43755027) (.lf 46270890 49493702))) (.spC (.spT (.lf 40918913 43712685) (.lf 46248307 49403395)) (.spT (.lf 40918913 43622357) (.lf 46248307 49313066))))) (.spC (.spC (.spC (.spT (.lf 40898923 43534631) (.lf 46225714 49222561)) (.spT (.lf 40898923 43444347) (.lf 46225714 49132276))) (.spC (.spT (.lf 40878963 43356904) (.lf 46203154 49042058)) (.spT (.lf 40878963 43266664) (.lf 46203154 48951817)))) (.spC (.spC (.spT (.lf 40878963 43198983) (.lf 46203154 48884137)) (.spT (.lf 40878963 43108743) (.lf 46203154 48793896))) (.spC (.spT (.lf 40878963 43041062) (.lf 46203154 48726216)) (.spT (.lf 40878963 43041062) (.lf 46203154 48635976))))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40878963 42977450) (.lf 46203154 48572363)) (.spT (.lf 40878963 42887209) (.lf 46203154 48482123))) (.spC (.spT (.lf 40878963 42819529) (.lf 46203154 48414442)) (.spT (.lf 40878963 42751849) (.lf 46203154 48346762)))) (.spC (.spC (.spT (.lf 40898923 42681491) (.lf 46225714 48279136)) (.spT (.lf 40898923 42613778) (.lf 46225714 48211423))) (.spC (.spT (.lf 40898923 42523493) (.lf 46225714 48121138)) (.spT (.lf 40873729 42475618) (.lf 46248285 48075996))))) (.spC (.spC (.spC (.spT (.lf 40918883 42407850) (.lf 46248274 48008227)) (.spT (.lf 40848491 42337369) (.lf 46270857 47940481))) (.spC (.spT (.lf 40938883 42359883) (.lf 46270879 47872624)) (.spT (.lf 40958873 42289411) (.lf 46293472 47804844)))) (.spC (.spC (.spT (.lf 40958843 42221636) (.lf 46293439 47737065)) (.spT (.lf 40978843 42173734) (.lf 46316043 47691856))) (.spC (.spT (.lf 40998881 42103157) (.lf 46338691 47623977)) (.spT (.lf 41018900 42055208) (.lf 46361318 47578725)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41018608 41987941) (.lf 46360987 47511418)) (.spT (.lf 41038646 41939946) (.lf 46383635 47466122))) (.spC (.spT (.lf 41058665 41959965) (.lf 46406261 47398199)) (.spT (.lf 41078723 41911968) (.lf 46428932 47352858)))) (.spC (.spC (.spT (.lf 41098800 41863990) (.lf 46451624 47307540)) (.spT (.lf 41118878 41815945) (.lf 46474317 47262154))) (.spC (.spT (.lf 41159033 41765264) (.lf 46519702 47216792)) (.spT (.lf 41179130 41717173) (.lf 46542417 47171362))))) (.spC (.spC (.spC (.spT (.lf 41198953 41669339) (.lf 46564821 47126154)) (.spT (.lf 41219070 41598464) (.lf 46587558 47057944))) (.spC (.spT (.lf 41239187 41550259) (.lf 46610295 47012403)) (.spT (.lf 41279499 41522139) (.lf 46655857 46989622)))) (.spC (.spC (.spT (.lf 41299714 41473788) (.lf 46678705 46943948)) (.spT (.lf 41294436 41468465) (.lf 46724312 46898341))) (.spC (.spT (.lf 41360270 41465789) (.lf 46747149 46852668)) (.spT (.lf 41400681 41437689) (.lf 46792823 46829831))))))) = true) :=
  ⟨c4_B8_sub_104, c4_B8_sub_105, c4_B8_sub_106⟩
