-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P07_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:15.303364+00:00
-- url     : https://prove2.me/submissions/75853460-f9af-4ab8-b537-156a08ace301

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

private theorem c4_B0a_sub_118_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32930142 32930142) (.lf 35312653 35592581)) (.spT (.lf 32874721 32874721) (.lf 35260976 35540904))) (.lf 45532279 45532279)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32820001 32820001) (.lf 35209349 35486989)) (.spT (.lf 32765972 32765972) (.lf 35140648 35418288))) (.lf 45405055 45405055)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32712624 32712624) (.lf 35089222 35367034)) (.spT (.lf 32659948 32659948) (.lf 35037847 35315659))) (.lf 45281264 45281264)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32607932 32607932) (.lf 34984114 35262098)) (.spT (.lf 32556569 32556569) (.lf 34932917 35210901))) (.lf 45160807 45160807)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32505847 32505847) (.lf 34882166 35160321)) (.spT (.lf 32455758 32455758) (.lf 34831119 35109274))) (.lf 45043587 45043587)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32406293 32406293) (.lf 34777700 35053552)) (.spT (.lf 32357443 32357443) (.lf 34726806 35002658))) (.lf 44929511 44929511)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32309200 32309200) (.lf 34675986 34952015)) (.spT (.lf 32261554 32261554) (.lf 34625240 34901270))) (.lf 44818490 44818490)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32214497 32214497) (.lf 34574578 34850754)) (.spT (.lf 32168021 32168021) (.lf 34540830 34817006))) (.lf 44710438 44710438)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32122118 32122118) (.lf 34490206 34766530)) (.spT (.lf 32076780 32076780) (.lf 34439708 34716032))) (.lf 44605274 44605274)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32032000 32032000) (.lf 34389292 34665763)) (.spT (.lf 31987769 31987769) (.lf 34355709 34632180))) (.lf 44502916 44502916)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31944080 31944080) (.lf 34300615 34577213)) (.spT (.lf 31900926 31900926) (.lf 34250419 34527017))) (.lf 44403290 44403290)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31858299 31858299) (.lf 34216996 34493740)) (.spT (.lf 31816193 31816193) (.lf 34166922 34443667))) (.lf 44306321 44306321)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31774601 31774601) (.lf 34133635 34410526)) (.spT (.lf 31733515 31733515) (.lf 34083684 34360574))) (.lf 44211939 44211939)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31692930 31692930) (.lf 34050383 34327418)) (.spT (.lf 31652837 31652837) (.lf 34000553 34277588))) (.lf 44120075 44120075)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p14 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31613232 31613232) (.lf 33967422 34244573)) (.spT (.lf 31574108 31574108) (.lf 33917689 34194841))) (.lf 44030663 44030663)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_118_p15 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31535457 31535457) (.lf 33884599 34161866)) (.spT (.lf 31497275 31497275) (.lf 33851508 34128776))) (.lf 43943640 43943640)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_118 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32930142 32930142) (.lf 35312653 35592581)) (.spT (.lf 32874721 32874721) (.lf 35260976 35540904))) (.lf 45532279 45532279)) (.spT (.spC (.spT (.lf 32820001 32820001) (.lf 35209349 35486989)) (.spT (.lf 32765972 32765972) (.lf 35140648 35418288))) (.lf 45405055 45405055))) (.spC (.spT (.spC (.spT (.lf 32712624 32712624) (.lf 35089222 35367034)) (.spT (.lf 32659948 32659948) (.lf 35037847 35315659))) (.lf 45281264 45281264)) (.spT (.spC (.spT (.lf 32607932 32607932) (.lf 34984114 35262098)) (.spT (.lf 32556569 32556569) (.lf 34932917 35210901))) (.lf 45160807 45160807)))) (.spC (.spC (.spT (.spC (.spT (.lf 32505847 32505847) (.lf 34882166 35160321)) (.spT (.lf 32455758 32455758) (.lf 34831119 35109274))) (.lf 45043587 45043587)) (.spT (.spC (.spT (.lf 32406293 32406293) (.lf 34777700 35053552)) (.spT (.lf 32357443 32357443) (.lf 34726806 35002658))) (.lf 44929511 44929511))) (.spC (.spT (.spC (.spT (.lf 32309200 32309200) (.lf 34675986 34952015)) (.spT (.lf 32261554 32261554) (.lf 34625240 34901270))) (.lf 44818490 44818490)) (.spT (.spC (.spT (.lf 32214497 32214497) (.lf 34574578 34850754)) (.spT (.lf 32168021 32168021) (.lf 34540830 34817006))) (.lf 44710438 44710438))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32122118 32122118) (.lf 34490206 34766530)) (.spT (.lf 32076780 32076780) (.lf 34439708 34716032))) (.lf 44605274 44605274)) (.spT (.spC (.spT (.lf 32032000 32032000) (.lf 34389292 34665763)) (.spT (.lf 31987769 31987769) (.lf 34355709 34632180))) (.lf 44502916 44502916))) (.spC (.spT (.spC (.spT (.lf 31944080 31944080) (.lf 34300615 34577213)) (.spT (.lf 31900926 31900926) (.lf 34250419 34527017))) (.lf 44403290 44403290)) (.spT (.spC (.spT (.lf 31858299 31858299) (.lf 34216996 34493740)) (.spT (.lf 31816193 31816193) (.lf 34166922 34443667))) (.lf 44306321 44306321)))) (.spC (.spC (.spT (.spC (.spT (.lf 31774601 31774601) (.lf 34133635 34410526)) (.spT (.lf 31733515 31733515) (.lf 34083684 34360574))) (.lf 44211939 44211939)) (.spT (.spC (.spT (.lf 31692930 31692930) (.lf 34050383 34327418)) (.spT (.lf 31652837 31652837) (.lf 34000553 34277588))) (.lf 44120075 44120075))) (.spC (.spT (.spC (.spT (.lf 31613232 31613232) (.lf 33967422 34244573)) (.spT (.lf 31574108 31574108) (.lf 33917689 34194841))) (.lf 44030663 44030663)) (.spT (.spC (.spT (.lf 31535457 31535457) (.lf 33884599 34161866)) (.spT (.lf 31497275 31497275) (.lf 33851508 34128776))) (.lf 43943640 43943640)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p0 c4_B0a_sub_118_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p2 c4_B0a_sub_118_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p4 c4_B0a_sub_118_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p6 c4_B0a_sub_118_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p8 c4_B0a_sub_118_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p10 c4_B0a_sub_118_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p12 c4_B0a_sub_118_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B0a_sub_118_p14 c4_B0a_sub_118_p15))))

private theorem c4_B0a_sub_119_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31459556 31459556) (.lf 33805708 34083113)) (.spT (.lf 31422292 31422292) (.lf 33772694 34050100))) (.lf 43858945 43858945)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31385479 31385479) (.lf 33723271 34000792)) (.spT (.lf 31349111 31349111) (.lf 33690322 33967843))) (.lf 43776518 43776518)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31313182 31313182) (.lf 33657469 33935105)) (.spT (.lf 31277687 31277687) (.lf 33624584 33902220))) (.lf 43696302 43696302)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31242620 31242620) (.lf 33575386 33853137)) (.spT (.lf 31207976 31207976) (.lf 33542565 33820316))) (.lf 43618243 43618243)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31173750 31173750) (.lf 33516613 33794442)) (.spT (.lf 31139937 31139937) (.lf 33483930 33761759))) (.lf 43542286 43542286)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31106531 31106531) (.lf 33434905 33712849)) (.spT (.lf 31073527 31073527) (.lf 33402286 33680229))) (.lf 43468381 43468381)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31040921 31040921) (.lf 33369706 33647764)) (.spT (.lf 31008708 31008708) (.lf 33337151 33615208))) (.lf 43396477 43396477)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30976883 30976883) (.lf 33304595 33582738)) (.spT (.lf 30945442 30945442) (.lf 33272087 33550230))) (.lf 43326527 43326527)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30914379 30914379) (.lf 33239762 33518019)) (.spT (.lf 30883691 30883691) (.lf 33223540 33501796))) (.lf 43258484 43258484)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30853373 30853373) (.lf 33191095 33469437)) (.spT (.lf 30823420 30823420) (.lf 33158697 33437040))) (.lf 43192303 43192303)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30793829 30793829) (.lf 33126363 33404790)) (.spT (.lf 30764595 30764595) (.lf 33094013 33372441))) (.lf 43127941 43127941)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30735714 30735714) (.lf 33061726 33340267)) (.spT (.lf 30707182 30707182) (.lf 33029439 33307980))) (.lf 43065355 43065355)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30678994 30678994) (.lf 33013382 33292008)) (.spT (.lf 30651148 30651148) (.lf 32981142 33259768))) (.lf 43004504 43004504)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30623639 30623639) (.lf 32948974 33227684)) (.spT (.lf 30596462 30596462) (.lf 32916781 33195491))) (.lf 42945350 42945350)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p14 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30569616 30569616) (.lf 32900732 33179527)) (.spT (.lf 30543095 30543095) (.lf 32868587 33147382))) (.lf 42887854 42887854)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_119_p15 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30516896 30516896) (.lf 32836535 33115415)) (.spT (.lf 30491016 30491016) (.lf 32820486 33099366))) (.lf 42831979 42831979)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_119 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31459556 31459556) (.lf 33805708 34083113)) (.spT (.lf 31422292 31422292) (.lf 33772694 34050100))) (.lf 43858945 43858945)) (.spT (.spC (.spT (.lf 31385479 31385479) (.lf 33723271 34000792)) (.spT (.lf 31349111 31349111) (.lf 33690322 33967843))) (.lf 43776518 43776518))) (.spC (.spT (.spC (.spT (.lf 31313182 31313182) (.lf 33657469 33935105)) (.spT (.lf 31277687 31277687) (.lf 33624584 33902220))) (.lf 43696302 43696302)) (.spT (.spC (.spT (.lf 31242620 31242620) (.lf 33575386 33853137)) (.spT (.lf 31207976 31207976) (.lf 33542565 33820316))) (.lf 43618243 43618243)))) (.spC (.spC (.spT (.spC (.spT (.lf 31173750 31173750) (.lf 33516613 33794442)) (.spT (.lf 31139937 31139937) (.lf 33483930 33761759))) (.lf 43542286 43542286)) (.spT (.spC (.spT (.lf 31106531 31106531) (.lf 33434905 33712849)) (.spT (.lf 31073527 31073527) (.lf 33402286 33680229))) (.lf 43468381 43468381))) (.spC (.spT (.spC (.spT (.lf 31040921 31040921) (.lf 33369706 33647764)) (.spT (.lf 31008708 31008708) (.lf 33337151 33615208))) (.lf 43396477 43396477)) (.spT (.spC (.spT (.lf 30976883 30976883) (.lf 33304595 33582738)) (.spT (.lf 30945442 30945442) (.lf 33272087 33550230))) (.lf 43326527 43326527))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 30914379 30914379) (.lf 33239762 33518019)) (.spT (.lf 30883691 30883691) (.lf 33223540 33501796))) (.lf 43258484 43258484)) (.spT (.spC (.spT (.lf 30853373 30853373) (.lf 33191095 33469437)) (.spT (.lf 30823420 30823420) (.lf 33158697 33437040))) (.lf 43192303 43192303))) (.spC (.spT (.spC (.spT (.lf 30793829 30793829) (.lf 33126363 33404790)) (.spT (.lf 30764595 30764595) (.lf 33094013 33372441))) (.lf 43127941 43127941)) (.spT (.spC (.spT (.lf 30735714 30735714) (.lf 33061726 33340267)) (.spT (.lf 30707182 30707182) (.lf 33029439 33307980))) (.lf 43065355 43065355)))) (.spC (.spC (.spT (.spC (.spT (.lf 30678994 30678994) (.lf 33013382 33292008)) (.spT (.lf 30651148 30651148) (.lf 32981142 33259768))) (.lf 43004504 43004504)) (.spT (.spC (.spT (.lf 30623639 30623639) (.lf 32948974 33227684)) (.spT (.lf 30596462 30596462) (.lf 32916781 33195491))) (.lf 42945350 42945350))) (.spC (.spT (.spC (.spT (.lf 30569616 30569616) (.lf 32900732 33179527)) (.spT (.lf 30543095 30543095) (.lf 32868587 33147382))) (.lf 42887854 42887854)) (.spT (.spC (.spT (.lf 30516896 30516896) (.lf 32836535 33115415)) (.spT (.lf 30491016 30491016) (.lf 32820486 33099366))) (.lf 42831979 42831979)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p0 c4_B0a_sub_119_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p2 c4_B0a_sub_119_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p4 c4_B0a_sub_119_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p6 c4_B0a_sub_119_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p8 c4_B0a_sub_119_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p10 c4_B0a_sub_119_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p12 c4_B0a_sub_119_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B0a_sub_119_p14 c4_B0a_sub_119_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32930142 32930142) (.lf 35312653 35592581)) (.spT (.lf 32874721 32874721) (.lf 35260976 35540904))) (.lf 45532279 45532279)) (.spT (.spC (.spT (.lf 32820001 32820001) (.lf 35209349 35486989)) (.spT (.lf 32765972 32765972) (.lf 35140648 35418288))) (.lf 45405055 45405055))) (.spC (.spT (.spC (.spT (.lf 32712624 32712624) (.lf 35089222 35367034)) (.spT (.lf 32659948 32659948) (.lf 35037847 35315659))) (.lf 45281264 45281264)) (.spT (.spC (.spT (.lf 32607932 32607932) (.lf 34984114 35262098)) (.spT (.lf 32556569 32556569) (.lf 34932917 35210901))) (.lf 45160807 45160807)))) (.spC (.spC (.spT (.spC (.spT (.lf 32505847 32505847) (.lf 34882166 35160321)) (.spT (.lf 32455758 32455758) (.lf 34831119 35109274))) (.lf 45043587 45043587)) (.spT (.spC (.spT (.lf 32406293 32406293) (.lf 34777700 35053552)) (.spT (.lf 32357443 32357443) (.lf 34726806 35002658))) (.lf 44929511 44929511))) (.spC (.spT (.spC (.spT (.lf 32309200 32309200) (.lf 34675986 34952015)) (.spT (.lf 32261554 32261554) (.lf 34625240 34901270))) (.lf 44818490 44818490)) (.spT (.spC (.spT (.lf 32214497 32214497) (.lf 34574578 34850754)) (.spT (.lf 32168021 32168021) (.lf 34540830 34817006))) (.lf 44710438 44710438))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32122118 32122118) (.lf 34490206 34766530)) (.spT (.lf 32076780 32076780) (.lf 34439708 34716032))) (.lf 44605274 44605274)) (.spT (.spC (.spT (.lf 32032000 32032000) (.lf 34389292 34665763)) (.spT (.lf 31987769 31987769) (.lf 34355709 34632180))) (.lf 44502916 44502916))) (.spC (.spT (.spC (.spT (.lf 31944080 31944080) (.lf 34300615 34577213)) (.spT (.lf 31900926 31900926) (.lf 34250419 34527017))) (.lf 44403290 44403290)) (.spT (.spC (.spT (.lf 31858299 31858299) (.lf 34216996 34493740)) (.spT (.lf 31816193 31816193) (.lf 34166922 34443667))) (.lf 44306321 44306321)))) (.spC (.spC (.spT (.spC (.spT (.lf 31774601 31774601) (.lf 34133635 34410526)) (.spT (.lf 31733515 31733515) (.lf 34083684 34360574))) (.lf 44211939 44211939)) (.spT (.spC (.spT (.lf 31692930 31692930) (.lf 34050383 34327418)) (.spT (.lf 31652837 31652837) (.lf 34000553 34277588))) (.lf 44120075 44120075))) (.spC (.spT (.spC (.spT (.lf 31613232 31613232) (.lf 33967422 34244573)) (.spT (.lf 31574108 31574108) (.lf 33917689 34194841))) (.lf 44030663 44030663)) (.spT (.spC (.spT (.lf 31535457 31535457) (.lf 33884599 34161866)) (.spT (.lf 31497275 31497275) (.lf 33851508 34128776))) (.lf 43943640 43943640)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 31459556 31459556) (.lf 33805708 34083113)) (.spT (.lf 31422292 31422292) (.lf 33772694 34050100))) (.lf 43858945 43858945)) (.spT (.spC (.spT (.lf 31385479 31385479) (.lf 33723271 34000792)) (.spT (.lf 31349111 31349111) (.lf 33690322 33967843))) (.lf 43776518 43776518))) (.spC (.spT (.spC (.spT (.lf 31313182 31313182) (.lf 33657469 33935105)) (.spT (.lf 31277687 31277687) (.lf 33624584 33902220))) (.lf 43696302 43696302)) (.spT (.spC (.spT (.lf 31242620 31242620) (.lf 33575386 33853137)) (.spT (.lf 31207976 31207976) (.lf 33542565 33820316))) (.lf 43618243 43618243)))) (.spC (.spC (.spT (.spC (.spT (.lf 31173750 31173750) (.lf 33516613 33794442)) (.spT (.lf 31139937 31139937) (.lf 33483930 33761759))) (.lf 43542286 43542286)) (.spT (.spC (.spT (.lf 31106531 31106531) (.lf 33434905 33712849)) (.spT (.lf 31073527 31073527) (.lf 33402286 33680229))) (.lf 43468381 43468381))) (.spC (.spT (.spC (.spT (.lf 31040921 31040921) (.lf 33369706 33647764)) (.spT (.lf 31008708 31008708) (.lf 33337151 33615208))) (.lf 43396477 43396477)) (.spT (.spC (.spT (.lf 30976883 30976883) (.lf 33304595 33582738)) (.spT (.lf 30945442 30945442) (.lf 33272087 33550230))) (.lf 43326527 43326527))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 30914379 30914379) (.lf 33239762 33518019)) (.spT (.lf 30883691 30883691) (.lf 33223540 33501796))) (.lf 43258484 43258484)) (.spT (.spC (.spT (.lf 30853373 30853373) (.lf 33191095 33469437)) (.spT (.lf 30823420 30823420) (.lf 33158697 33437040))) (.lf 43192303 43192303))) (.spC (.spT (.spC (.spT (.lf 30793829 30793829) (.lf 33126363 33404790)) (.spT (.lf 30764595 30764595) (.lf 33094013 33372441))) (.lf 43127941 43127941)) (.spT (.spC (.spT (.lf 30735714 30735714) (.lf 33061726 33340267)) (.spT (.lf 30707182 30707182) (.lf 33029439 33307980))) (.lf 43065355 43065355)))) (.spC (.spC (.spT (.spC (.spT (.lf 30678994 30678994) (.lf 33013382 33292008)) (.spT (.lf 30651148 30651148) (.lf 32981142 33259768))) (.lf 43004504 43004504)) (.spT (.spC (.spT (.lf 30623639 30623639) (.lf 32948974 33227684)) (.spT (.lf 30596462 30596462) (.lf 32916781 33195491))) (.lf 42945350 42945350))) (.spC (.spT (.spC (.spT (.lf 30569616 30569616) (.lf 32900732 33179527)) (.spT (.lf 30543095 30543095) (.lf 32868587 33147382))) (.lf 42887854 42887854)) (.spT (.spC (.spT (.lf 30516896 30516896) (.lf 32836535 33115415)) (.spT (.lf 30491016 30491016) (.lf 32820486 33099366))) (.lf 42831979 42831979)))))) = true) :=
  ⟨c4_B0a_sub_118, c4_B0a_sub_119⟩
