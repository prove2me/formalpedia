-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:44.299219+00:00
-- url     : https://prove2.me/submissions/758d914f-61e7-463d-a1c8-18e3e99accf3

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

private theorem c4_B8_sub_92_p0 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16181500 18487072) (.lf 19002128 21604608)) (.spT (.lf 16173614 18451550) (.lf 18992868 21567567))) (.lf 30075946 34142956)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p1 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16157808 18426285) (.lf 18974307 21539258)) (.spT (.lf 16142060 18392333) (.lf 18955813 21502271))) (.lf 30031911 34050001)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p2 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16142060 18362684) (.lf 18955813 21472622)) (.spT (.lf 16126327 18328764) (.lf 18937338 21435671))) (.lf 29954865 33912572)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p3 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16118437 18304758) (.lf 18928073 21410145)) (.spT (.lf 16110582 18278599) (.lf 18918849 21382472))) (.lf 29958734 33831891)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p4 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16102719 18249060) (.lf 18909615 21351418)) (.spT (.lf 16087025 18224438) (.lf 18891185 21323773))) (.lf 29929520 33742621)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p5 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16087002 18195889) (.lf 18891158 21295219)) (.spT (.lf 16071322 18162084) (.lf 18872746 21258394))) (.lf 29900306 33665121)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p6 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16063487 18135493) (.lf 18863544 21230293)) (.spT (.lf 16055658 18109423) (.lf 18854351 21202715))) (.lf 29856599 33572920)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p7 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16047800 18079702) (.lf 18845122 21171479)) (.spT (.lf 16039979 18053657) (.lf 18835939 21143928))) (.lf 29827443 33483686)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p8 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16032189 18029667) (.lf 18826790 21118437)) (.spT (.lf 16024376 18003648) (.lf 18817616 21090913))) (.lf 29798427 33418666)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p9 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16016532 17973966) (.lf 18808405 21059720)) (.spT (.lf 16000922 17940310) (.lf 18790073 21023056))) (.lf 29769327 33329605)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p10 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16000906 17921010) (.lf 18790055 21003753)) (.spT (.lf 15985311 17896544) (.lf 18771741 20976283))) (.lf 29740284 33252511)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p11 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15978789 17861802) (.lf 18764082 20940284)) (.spT (.lf 15978789 17843460) (.lf 18764082 20921942))) (.lf 29711241 33175463)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p12 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15971002 17818073) (.lf 18754938 20895055)) (.spT (.lf 15963200 17792090) (.lf 18745776 20867569))) (.lf 29634989 33051255)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p13 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15955405 17765251) (.lf 18736623 20839229)) (.spT (.lf 16020765 17812448) (.lf 18727469 20811769))) (.lf 29606049 32927185)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p14 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16012957 17788254) (.lf 18718343 20786113)) (.spT (.lf 16005135 17762285) (.lf 18709199 20758681))) (.lf 29577165 32862276)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_92_p15 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15997320 17744590) (.lf 18700063 20739522)) (.spT (.lf 15989505 17718647) (.lf 18690928 20712116))) (.lf 29595407 32785621)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_92 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16181500 18487072) (.lf 19002128 21604608)) (.spT (.lf 16173614 18451550) (.lf 18992868 21567567))) (.lf 30075946 34142956)) (.spT (.spC (.spT (.lf 16157808 18426285) (.lf 18974307 21539258)) (.spT (.lf 16142060 18392333) (.lf 18955813 21502271))) (.lf 30031911 34050001))) (.spC (.spT (.spC (.spT (.lf 16142060 18362684) (.lf 18955813 21472622)) (.spT (.lf 16126327 18328764) (.lf 18937338 21435671))) (.lf 29954865 33912572)) (.spT (.spC (.spT (.lf 16118437 18304758) (.lf 18928073 21410145)) (.spT (.lf 16110582 18278599) (.lf 18918849 21382472))) (.lf 29958734 33831891)))) (.spC (.spC (.spT (.spC (.spT (.lf 16102719 18249060) (.lf 18909615 21351418)) (.spT (.lf 16087025 18224438) (.lf 18891185 21323773))) (.lf 29929520 33742621)) (.spT (.spC (.spT (.lf 16087002 18195889) (.lf 18891158 21295219)) (.spT (.lf 16071322 18162084) (.lf 18872746 21258394))) (.lf 29900306 33665121))) (.spC (.spT (.spC (.spT (.lf 16063487 18135493) (.lf 18863544 21230293)) (.spT (.lf 16055658 18109423) (.lf 18854351 21202715))) (.lf 29856599 33572920)) (.spT (.spC (.spT (.lf 16047800 18079702) (.lf 18845122 21171479)) (.spT (.lf 16039979 18053657) (.lf 18835939 21143928))) (.lf 29827443 33483686))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16032189 18029667) (.lf 18826790 21118437)) (.spT (.lf 16024376 18003648) (.lf 18817616 21090913))) (.lf 29798427 33418666)) (.spT (.spC (.spT (.lf 16016532 17973966) (.lf 18808405 21059720)) (.spT (.lf 16000922 17940310) (.lf 18790073 21023056))) (.lf 29769327 33329605))) (.spC (.spT (.spC (.spT (.lf 16000906 17921010) (.lf 18790055 21003753)) (.spT (.lf 15985311 17896544) (.lf 18771741 20976283))) (.lf 29740284 33252511)) (.spT (.spC (.spT (.lf 15978789 17861802) (.lf 18764082 20940284)) (.spT (.lf 15978789 17843460) (.lf 18764082 20921942))) (.lf 29711241 33175463)))) (.spC (.spC (.spT (.spC (.spT (.lf 15971002 17818073) (.lf 18754938 20895055)) (.spT (.lf 15963200 17792090) (.lf 18745776 20867569))) (.lf 29634989 33051255)) (.spT (.spC (.spT (.lf 15955405 17765251) (.lf 18736623 20839229)) (.spT (.lf 16020765 17812448) (.lf 18727469 20811769))) (.lf 29606049 32927185))) (.spC (.spT (.spC (.spT (.lf 16012957 17788254) (.lf 18718343 20786113)) (.spT (.lf 16005135 17762285) (.lf 18709199 20758681))) (.lf 29577165 32862276)) (.spT (.spC (.spT (.lf 15997320 17744590) (.lf 18700063 20739522)) (.spT (.lf 15989505 17718647) (.lf 18690928 20712116))) (.lf 29595407 32785621)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p0 c4_B8_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p2 c4_B8_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p4 c4_B8_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p6 c4_B8_sub_92_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p8 c4_B8_sub_92_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p10 c4_B8_sub_92_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p12 c4_B8_sub_92_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B8_sub_92_p14 c4_B8_sub_92_p15))))

private theorem c4_B8_sub_93_p0 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42139266 49281876) (.lf 47732974 55807868)) (.spT (.lf 42077599 49105151) (.lf 47663121 55621593))) (.spC (.spT (.lf 41995446 48931826) (.lf 47570063 55435545)) (.spT (.lf 41933989 48755704) (.lf 47500448 55249906)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p1 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41852046 48559435) (.lf 47407628 55040946)) (.spT (.lf 41790799 48383915) (.lf 47338251 54855941))) (.spC (.spT (.lf 41729612 48231748) (.lf 47268941 54694298)) (.spT (.lf 41648189 48059893) (.lf 47176709 54509834)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p2 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41587641 47885598) (.lf 47108124 54326162)) (.spT (.lf 41526781 47711187) (.lf 47039185 54142326))) (.spC (.spT (.lf 41465921 47536865) (.lf 46970246 53958579)) (.spT (.lf 41405239 47385877) (.lf 46901509 53798193)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p3 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41344675 47235181) (.lf 46832906 53638118)) (.spT (.lf 41212957 47081511) (.lf 46787215 53478201))) (.spC (.spT (.lf 41152626 47022339) (.lf 46718724 53318417)) (.spT (.lf 41092373 46849151) (.lf 46650322 53136011)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p4 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41033168 46701782) (.lf 46583109 52979584)) (.spT (.lf 40993116 46571503) (.lf 46537640 52843177))) (.spC (.spT (.lf 40933087 46421634) (.lf 46469491 52684124)) (.spT (.lf 40893133 46268993) (.lf 46424133 52525370)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p5 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40878471 46164522) (.lf 46356096 52366460)) (.spT (.lf 40793345 45989607) (.lf 46310848 52230718))) (.spC (.spT (.lf 40753527 45927872) (.lf 46265645 52072528)) (.spT (.lf 40738974 45801391) (.lf 46197906 51937050)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p6 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40699652 45673412) (.lf 46153315 51803149)) (.spT (.lf 40634730 45541190) (.lf 46130780 51667934))) (.spC (.spT (.lf 40595144 45412339) (.lf 46085840 51533115)) (.spT (.lf 40555520 45283362) (.lf 46040856 51398164)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_93_p7 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40585991 45225225) (.lf 45973512 51241290)) (.spT (.lf 40476426 45026175) (.lf 45951064 51129050))) (.spC (.spT (.lf 40526578 44987236) (.lf 45906212 50994494)) (.spT (.lf 40506799 44945359) (.lf 45883808 50860069)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_93 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42139266 49281876) (.lf 47732974 55807868)) (.spT (.lf 42077599 49105151) (.lf 47663121 55621593))) (.spC (.spT (.lf 41995446 48931826) (.lf 47570063 55435545)) (.spT (.lf 41933989 48755704) (.lf 47500448 55249906)))) (.spC (.spC (.spT (.lf 41852046 48559435) (.lf 47407628 55040946)) (.spT (.lf 41790799 48383915) (.lf 47338251 54855941))) (.spC (.spT (.lf 41729612 48231748) (.lf 47268941 54694298)) (.spT (.lf 41648189 48059893) (.lf 47176709 54509834))))) (.spC (.spC (.spC (.spT (.lf 41587641 47885598) (.lf 47108124 54326162)) (.spT (.lf 41526781 47711187) (.lf 47039185 54142326))) (.spC (.spT (.lf 41465921 47536865) (.lf 46970246 53958579)) (.spT (.lf 41405239 47385877) (.lf 46901509 53798193)))) (.spC (.spC (.spT (.lf 41344675 47235181) (.lf 46832906 53638118)) (.spT (.lf 41212957 47081511) (.lf 46787215 53478201))) (.spC (.spT (.lf 41152626 47022339) (.lf 46718724 53318417)) (.spT (.lf 41092373 46849151) (.lf 46650322 53136011)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41033168 46701782) (.lf 46583109 52979584)) (.spT (.lf 40993116 46571503) (.lf 46537640 52843177))) (.spC (.spT (.lf 40933087 46421634) (.lf 46469491 52684124)) (.spT (.lf 40893133 46268993) (.lf 46424133 52525370)))) (.spC (.spC (.spT (.lf 40878471 46164522) (.lf 46356096 52366460)) (.spT (.lf 40793345 45989607) (.lf 46310848 52230718))) (.spC (.spT (.lf 40753527 45927872) (.lf 46265645 52072528)) (.spT (.lf 40738974 45801391) (.lf 46197906 51937050))))) (.spC (.spC (.spC (.spT (.lf 40699652 45673412) (.lf 46153315 51803149)) (.spT (.lf 40634730 45541190) (.lf 46130780 51667934))) (.spC (.spT (.lf 40595144 45412339) (.lf 46085840 51533115)) (.spT (.lf 40555520 45283362) (.lf 46040856 51398164)))) (.spC (.spC (.spT (.lf 40585991 45225225) (.lf 45973512 51241290)) (.spT (.lf 40476426 45026175) (.lf 45951064 51129050))) (.spC (.spT (.lf 40526578 44987236) (.lf 45906212 50994494)) (.spT (.lf 40506799 44945359) (.lf 45883808 50860069))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B8_sub_93_p0 c4_B8_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B8_sub_93_p2 c4_B8_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B8_sub_93_p4 c4_B8_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B8_sub_93_p6 c4_B8_sub_93_p7)))

private theorem c4_B8_sub_94_p0 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70050837 81961261) (.lf 81513702 95334603)) (.spT (.lf 69811872 81331573) (.lf 81235633 94659294))) (.spC (.spT (.lf 69573771 80743764) (.lf 80958570 94026029)) (.spT (.lf 69651483 80433225) (.lf 80682261 93354993)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_94_p1 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69447284 79880455) (.lf 80445722 92764340)) (.spT (.lf 69244222 79447531) (.lf 80210501 92137083))) (.spC (.spT (.lf 69041818 78937834) (.lf 79976043 91590294)) (.spT (.lf 68873424 78422516) (.lf 79780980 91044116)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_94_p2 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68518814 77879529) (.lf 79550188 90464617)) (.spT (.lf 68385119 77438425) (.lf 79394968 89998957))) (.spC (.spT (.lf 68218537 77043961) (.lf 79201566 89419205)) (.spT (.lf 68085557 76604917) (.lf 79047177 88956038)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_94_p3 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67952900 76167388) (.lf 78893163 88494445)) (.spT (.lf 67820309 75883415) (.lf 78739225 88032631))) (.spC (.spT (.lf 67687976 75446207) (.lf 78585587 87571718)) (.spT (.lf 67555902 75009853) (.lf 78432249 87111704)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_94 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 70050837 81961261) (.lf 81513702 95334603)) (.spT (.lf 69811872 81331573) (.lf 81235633 94659294))) (.spC (.spT (.lf 69573771 80743764) (.lf 80958570 94026029)) (.spT (.lf 69651483 80433225) (.lf 80682261 93354993)))) (.spC (.spC (.spT (.lf 69447284 79880455) (.lf 80445722 92764340)) (.spT (.lf 69244222 79447531) (.lf 80210501 92137083))) (.spC (.spT (.lf 69041818 78937834) (.lf 79976043 91590294)) (.spT (.lf 68873424 78422516) (.lf 79780980 91044116))))) (.spC (.spC (.spC (.spT (.lf 68518814 77879529) (.lf 79550188 90464617)) (.spT (.lf 68385119 77438425) (.lf 79394968 89998957))) (.spC (.spT (.lf 68218537 77043961) (.lf 79201566 89419205)) (.spT (.lf 68085557 76604917) (.lf 79047177 88956038)))) (.spC (.spC (.spT (.lf 67952900 76167388) (.lf 78893163 88494445)) (.spT (.lf 67820309 75883415) (.lf 78739225 88032631))) (.spC (.spT (.lf 67687976 75446207) (.lf 78585587 87571718)) (.spT (.lf 67555902 75009853) (.lf 78432249 87111704)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B8_sub_94_p0 c4_B8_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B8_sub_94_p2 c4_B8_sub_94_p3))

private theorem c4_B8_sub_95_p0 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125862917 147642095) (.lf 148483441 173742700)) (.spT (.lf 125704218 145481305) (.lf 147615962 171429423))) (.spC (.spT (.lf 124848125 143931760) (.lf 146610642 169130464)) (.spT (.lf 123669796 141911130) (.lf 145896165 166987034)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_95_p1 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123070201 140054654) (.lf 145188808 165008981)) (.spT (.lf 123155328 138312318) (.lf 144622770 163169357))) (.spC (.spT (.lf 122557486 136607647) (.lf 143920718 161344021)) (.spT (.lf 122079213 136139247) (.lf 143359076 159659095)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_95 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 125862917 147642095) (.lf 148483441 173742700)) (.spT (.lf 125704218 145481305) (.lf 147615962 171429423))) (.spC (.spT (.lf 124848125 143931760) (.lf 146610642 169130464)) (.spT (.lf 123669796 141911130) (.lf 145896165 166987034)))) (.spC (.spC (.spT (.lf 123070201 140054654) (.lf 145188808 165008981)) (.spT (.lf 123155328 138312318) (.lf 144622770 163169357))) (.spC (.spT (.lf 122557486 136607647) (.lf 143920718 161344021)) (.spT (.lf 122079213 136139247) (.lf 143359076 159659095))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B8_sub_95_p0 c4_B8_sub_95_p1)

theorem c4_B8_sub_96 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 236943735 276678674) (.lf 280822204 328235875)) (.spT (.lf 234183225 269911591) (.lf 277550489 319783945))) (.spC (.spT (.lf 231912111 262595983) (.lf 274858799 311984673)) (.spT (.lf 230110852 256575107) (.lf 272723973 305580196)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_97 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 451651365 526893357) (.lf 449004970 519836304)) (.lf 621413595 728093036)) (.spT (.spC (.lf 442759289 501646105) (.spT (.lf 399603838 448988381) (.lf 441894525 496457519))) (.lf 609566277 693165239))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_98 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 785405888 924994745) (.lf 866654772 1023170481)) (.spT (.lf 773396663 881417108) (.lf 851567939 974557351))) (.spC (.lf 1172178674 1367870481) (.lf 1172178674 1367870481))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_99 :
    evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1464057259 1718231990) (.lf 1739350077 2056091357)) (.spT (.lf 1996701436 2380580339) (.lf 2239039681 2676771527))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16181500 18487072) (.lf 19002128 21604608)) (.spT (.lf 16173614 18451550) (.lf 18992868 21567567))) (.lf 30075946 34142956)) (.spT (.spC (.spT (.lf 16157808 18426285) (.lf 18974307 21539258)) (.spT (.lf 16142060 18392333) (.lf 18955813 21502271))) (.lf 30031911 34050001))) (.spC (.spT (.spC (.spT (.lf 16142060 18362684) (.lf 18955813 21472622)) (.spT (.lf 16126327 18328764) (.lf 18937338 21435671))) (.lf 29954865 33912572)) (.spT (.spC (.spT (.lf 16118437 18304758) (.lf 18928073 21410145)) (.spT (.lf 16110582 18278599) (.lf 18918849 21382472))) (.lf 29958734 33831891)))) (.spC (.spC (.spT (.spC (.spT (.lf 16102719 18249060) (.lf 18909615 21351418)) (.spT (.lf 16087025 18224438) (.lf 18891185 21323773))) (.lf 29929520 33742621)) (.spT (.spC (.spT (.lf 16087002 18195889) (.lf 18891158 21295219)) (.spT (.lf 16071322 18162084) (.lf 18872746 21258394))) (.lf 29900306 33665121))) (.spC (.spT (.spC (.spT (.lf 16063487 18135493) (.lf 18863544 21230293)) (.spT (.lf 16055658 18109423) (.lf 18854351 21202715))) (.lf 29856599 33572920)) (.spT (.spC (.spT (.lf 16047800 18079702) (.lf 18845122 21171479)) (.spT (.lf 16039979 18053657) (.lf 18835939 21143928))) (.lf 29827443 33483686))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16032189 18029667) (.lf 18826790 21118437)) (.spT (.lf 16024376 18003648) (.lf 18817616 21090913))) (.lf 29798427 33418666)) (.spT (.spC (.spT (.lf 16016532 17973966) (.lf 18808405 21059720)) (.spT (.lf 16000922 17940310) (.lf 18790073 21023056))) (.lf 29769327 33329605))) (.spC (.spT (.spC (.spT (.lf 16000906 17921010) (.lf 18790055 21003753)) (.spT (.lf 15985311 17896544) (.lf 18771741 20976283))) (.lf 29740284 33252511)) (.spT (.spC (.spT (.lf 15978789 17861802) (.lf 18764082 20940284)) (.spT (.lf 15978789 17843460) (.lf 18764082 20921942))) (.lf 29711241 33175463)))) (.spC (.spC (.spT (.spC (.spT (.lf 15971002 17818073) (.lf 18754938 20895055)) (.spT (.lf 15963200 17792090) (.lf 18745776 20867569))) (.lf 29634989 33051255)) (.spT (.spC (.spT (.lf 15955405 17765251) (.lf 18736623 20839229)) (.spT (.lf 16020765 17812448) (.lf 18727469 20811769))) (.lf 29606049 32927185))) (.spC (.spT (.spC (.spT (.lf 16012957 17788254) (.lf 18718343 20786113)) (.spT (.lf 16005135 17762285) (.lf 18709199 20758681))) (.lf 29577165 32862276)) (.spT (.spC (.spT (.lf 15997320 17744590) (.lf 18700063 20739522)) (.spT (.lf 15989505 17718647) (.lf 18690928 20712116))) (.lf 29595407 32785621)))))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42139266 49281876) (.lf 47732974 55807868)) (.spT (.lf 42077599 49105151) (.lf 47663121 55621593))) (.spC (.spT (.lf 41995446 48931826) (.lf 47570063 55435545)) (.spT (.lf 41933989 48755704) (.lf 47500448 55249906)))) (.spC (.spC (.spT (.lf 41852046 48559435) (.lf 47407628 55040946)) (.spT (.lf 41790799 48383915) (.lf 47338251 54855941))) (.spC (.spT (.lf 41729612 48231748) (.lf 47268941 54694298)) (.spT (.lf 41648189 48059893) (.lf 47176709 54509834))))) (.spC (.spC (.spC (.spT (.lf 41587641 47885598) (.lf 47108124 54326162)) (.spT (.lf 41526781 47711187) (.lf 47039185 54142326))) (.spC (.spT (.lf 41465921 47536865) (.lf 46970246 53958579)) (.spT (.lf 41405239 47385877) (.lf 46901509 53798193)))) (.spC (.spC (.spT (.lf 41344675 47235181) (.lf 46832906 53638118)) (.spT (.lf 41212957 47081511) (.lf 46787215 53478201))) (.spC (.spT (.lf 41152626 47022339) (.lf 46718724 53318417)) (.spT (.lf 41092373 46849151) (.lf 46650322 53136011)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41033168 46701782) (.lf 46583109 52979584)) (.spT (.lf 40993116 46571503) (.lf 46537640 52843177))) (.spC (.spT (.lf 40933087 46421634) (.lf 46469491 52684124)) (.spT (.lf 40893133 46268993) (.lf 46424133 52525370)))) (.spC (.spC (.spT (.lf 40878471 46164522) (.lf 46356096 52366460)) (.spT (.lf 40793345 45989607) (.lf 46310848 52230718))) (.spC (.spT (.lf 40753527 45927872) (.lf 46265645 52072528)) (.spT (.lf 40738974 45801391) (.lf 46197906 51937050))))) (.spC (.spC (.spC (.spT (.lf 40699652 45673412) (.lf 46153315 51803149)) (.spT (.lf 40634730 45541190) (.lf 46130780 51667934))) (.spC (.spT (.lf 40595144 45412339) (.lf 46085840 51533115)) (.spT (.lf 40555520 45283362) (.lf 46040856 51398164)))) (.spC (.spC (.spT (.lf 40585991 45225225) (.lf 45973512 51241290)) (.spT (.lf 40476426 45026175) (.lf 45951064 51129050))) (.spC (.spT (.lf 40526578 44987236) (.lf 45906212 50994494)) (.spT (.lf 40506799 44945359) (.lf 45883808 50860069))))))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 70050837 81961261) (.lf 81513702 95334603)) (.spT (.lf 69811872 81331573) (.lf 81235633 94659294))) (.spC (.spT (.lf 69573771 80743764) (.lf 80958570 94026029)) (.spT (.lf 69651483 80433225) (.lf 80682261 93354993)))) (.spC (.spC (.spT (.lf 69447284 79880455) (.lf 80445722 92764340)) (.spT (.lf 69244222 79447531) (.lf 80210501 92137083))) (.spC (.spT (.lf 69041818 78937834) (.lf 79976043 91590294)) (.spT (.lf 68873424 78422516) (.lf 79780980 91044116))))) (.spC (.spC (.spC (.spT (.lf 68518814 77879529) (.lf 79550188 90464617)) (.spT (.lf 68385119 77438425) (.lf 79394968 89998957))) (.spC (.spT (.lf 68218537 77043961) (.lf 79201566 89419205)) (.spT (.lf 68085557 76604917) (.lf 79047177 88956038)))) (.spC (.spC (.spT (.lf 67952900 76167388) (.lf 78893163 88494445)) (.spT (.lf 67820309 75883415) (.lf 78739225 88032631))) (.spC (.spT (.lf 67687976 75446207) (.lf 78585587 87571718)) (.spT (.lf 67555902 75009853) (.lf 78432249 87111704)))))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 125862917 147642095) (.lf 148483441 173742700)) (.spT (.lf 125704218 145481305) (.lf 147615962 171429423))) (.spC (.spT (.lf 124848125 143931760) (.lf 146610642 169130464)) (.spT (.lf 123669796 141911130) (.lf 145896165 166987034)))) (.spC (.spC (.spT (.lf 123070201 140054654) (.lf 145188808 165008981)) (.spT (.lf 123155328 138312318) (.lf 144622770 163169357))) (.spC (.spT (.lf 122557486 136607647) (.lf 143920718 161344021)) (.spT (.lf 122079213 136139247) (.lf 143359076 159659095))))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 236943735 276678674) (.lf 280822204 328235875)) (.spT (.lf 234183225 269911591) (.lf 277550489 319783945))) (.spC (.spT (.lf 231912111 262595983) (.lf 274858799 311984673)) (.spT (.lf 230110852 256575107) (.lf 272723973 305580196)))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 451651365 526893357) (.lf 449004970 519836304)) (.lf 621413595 728093036)) (.spT (.spC (.lf 442759289 501646105) (.spT (.lf 399603838 448988381) (.lf 441894525 496457519))) (.lf 609566277 693165239))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 785405888 924994745) (.lf 866654772 1023170481)) (.spT (.lf 773396663 881417108) (.lf 851567939 974557351))) (.spC (.lf 1172178674 1367870481) (.lf 1172178674 1367870481))) = true) ∧
    (evalC4Tree fn4_B8_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1464057259 1718231990) (.lf 1739350077 2056091357)) (.spT (.lf 1996701436 2380580339) (.lf 2239039681 2676771527))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B8_sub_92, c4_B8_sub_93, c4_B8_sub_94, c4_B8_sub_95, c4_B8_sub_96, c4_B8_sub_97, c4_B8_sub_98, c4_B8_sub_99, c4_B8_bot_s2_1⟩
