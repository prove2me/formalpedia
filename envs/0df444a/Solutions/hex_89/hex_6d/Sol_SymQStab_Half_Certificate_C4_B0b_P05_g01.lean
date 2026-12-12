-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:35.541266+00:00
-- url     : https://prove2.me/submissions/70426ba4-26d8-4f4f-aa25-81a4a6e34284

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_85_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101676856 101676856) (.lf 109552092 113347144)) (.spT (.lf 101774433 101774433) (.lf 109712569 113507621))) (.spC (.lf 147744565 153710223) (.lf 147744565 153710223))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101885316 101885316) (.lf 109873464 113610253)) (.spT (.lf 102008191 102008191) (.lf 110088271 113825059))) (.spC (.lf 148322821 154796913) (.lf 148322821 154796913))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102141898 102141898) (.lf 110303345 113977732)) (.spT (.lf 102285410 102285410) (.lf 110465238 114139626))) (.spC (.lf 149048833 155403620) (.lf 149048833 155403620))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102437813 102437813) (.lf 110658492 114366064)) (.spT (.lf 102598295 102598295) (.lf 110820352 114527924))) (.spC (.lf 149705114 156066598) (.lf 149705114 156066598))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102766128 102766128) (.lf 111090189 114727712)) (.spT (.lf 102940663 102940663) (.lf 111361273 114998796))) (.spC (.lf 150435833 156740222) (.lf 150435833 156740222))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103121315 103121315) (.lf 111578855 115166512)) (.spT (.lf 103307558 103307558) (.lf 111742221 115438789))) (.spC (.lf 151611511 157472739) (.lf 151611511 157472739))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103498920 103498920) (.lf 112015709 115642129)) (.spT (.lf 103694973 103694973) (.lf 112289452 115861123))) (.spC (.lf 152428275 158231017) (.lf 152428275 158231017))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103895329 103895329) (.lf 112454234 116075057)) (.spT (.lf 104099638 104099638) (.lf 112784334 116350141))) (.spC (.lf 153174741 158982543) (.lf 153174741 158982543))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104307581 104307581) (.lf 112950563 116608094)) (.spT (.lf 104518868 104518868) (.lf 113282445 116829348))) (.spC (.lf 154001481 160269206) (.lf 154001481 160269206))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104733235 104733235) (.lf 113503700 117097008)) (.spT (.lf 104950442 104950442) (.lf 113781351 117319129))) (.spC (.lf 154604226 161008846) (.lf 154604226 161008846))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105170268 105170268) (.lf 114032996 117613333)) (.spT (.lf 105392512 105392512) (.lf 114311125 117835836))) (.spC (.lf 155587568 161804982) (.lf 155587568 161804982))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105616989 105616989) (.lf 114632035 118095156)) (.spT (.lf 105843532 105843532) (.lf 114856144 118375293))) (.spC (.lf 156348759 162573914) (.lf 156348759 162573914))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106071984 106071984) (.lf 115149721 118673563)) (.spT (.lf 106302203 106302203) (.lf 115374403 118898246))) (.spC (.lf 157111236 163410322) (.lf 157111236 163410322))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106534057 106534057) (.lf 115656465 119163741)) (.spT (.lf 106767427 106767427) (.lf 115995303 119446105))) (.spC (.lf 157956747 164197728) (.lf 157956747 164197728))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p14 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107002200 107002200) (.lf 116222754 119723957)) (.spT (.lf 107238274 107238274) (.lf 116506640 120007842))) (.spC (.lf 158807694 165057329) (.lf 158807694 165057329))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_85_p15 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107475555 107475555) (.lf 116792027 120298696)) (.spT (.lf 107713953 107713953) (.lf 129872970 129872970))) (.spC (.lf 159735739 165675575) (.lf 160048333 165831872))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_85 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101676856 101676856) (.lf 109552092 113347144)) (.spT (.lf 101774433 101774433) (.lf 109712569 113507621))) (.spC (.lf 147744565 153710223) (.lf 147744565 153710223))) (.spT (.spC (.spT (.lf 101885316 101885316) (.lf 109873464 113610253)) (.spT (.lf 102008191 102008191) (.lf 110088271 113825059))) (.spC (.lf 148322821 154796913) (.lf 148322821 154796913)))) (.spC (.spT (.spC (.spT (.lf 102141898 102141898) (.lf 110303345 113977732)) (.spT (.lf 102285410 102285410) (.lf 110465238 114139626))) (.spC (.lf 149048833 155403620) (.lf 149048833 155403620))) (.spT (.spC (.spT (.lf 102437813 102437813) (.lf 110658492 114366064)) (.spT (.lf 102598295 102598295) (.lf 110820352 114527924))) (.spC (.lf 149705114 156066598) (.lf 149705114 156066598))))) (.spC (.spC (.spT (.spC (.spT (.lf 102766128 102766128) (.lf 111090189 114727712)) (.spT (.lf 102940663 102940663) (.lf 111361273 114998796))) (.spC (.lf 150435833 156740222) (.lf 150435833 156740222))) (.spT (.spC (.spT (.lf 103121315 103121315) (.lf 111578855 115166512)) (.spT (.lf 103307558 103307558) (.lf 111742221 115438789))) (.spC (.lf 151611511 157472739) (.lf 151611511 157472739)))) (.spC (.spT (.spC (.spT (.lf 103498920 103498920) (.lf 112015709 115642129)) (.spT (.lf 103694973 103694973) (.lf 112289452 115861123))) (.spC (.lf 152428275 158231017) (.lf 152428275 158231017))) (.spT (.spC (.spT (.lf 103895329 103895329) (.lf 112454234 116075057)) (.spT (.lf 104099638 104099638) (.lf 112784334 116350141))) (.spC (.lf 153174741 158982543) (.lf 153174741 158982543)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104307581 104307581) (.lf 112950563 116608094)) (.spT (.lf 104518868 104518868) (.lf 113282445 116829348))) (.spC (.lf 154001481 160269206) (.lf 154001481 160269206))) (.spT (.spC (.spT (.lf 104733235 104733235) (.lf 113503700 117097008)) (.spT (.lf 104950442 104950442) (.lf 113781351 117319129))) (.spC (.lf 154604226 161008846) (.lf 154604226 161008846)))) (.spC (.spT (.spC (.spT (.lf 105170268 105170268) (.lf 114032996 117613333)) (.spT (.lf 105392512 105392512) (.lf 114311125 117835836))) (.spC (.lf 155587568 161804982) (.lf 155587568 161804982))) (.spT (.spC (.spT (.lf 105616989 105616989) (.lf 114632035 118095156)) (.spT (.lf 105843532 105843532) (.lf 114856144 118375293))) (.spC (.lf 156348759 162573914) (.lf 156348759 162573914))))) (.spC (.spC (.spT (.spC (.spT (.lf 106071984 106071984) (.lf 115149721 118673563)) (.spT (.lf 106302203 106302203) (.lf 115374403 118898246))) (.spC (.lf 157111236 163410322) (.lf 157111236 163410322))) (.spT (.spC (.spT (.lf 106534057 106534057) (.lf 115656465 119163741)) (.spT (.lf 106767427 106767427) (.lf 115995303 119446105))) (.spC (.lf 157956747 164197728) (.lf 157956747 164197728)))) (.spC (.spT (.spC (.spT (.lf 107002200 107002200) (.lf 116222754 119723957)) (.spT (.lf 107238274 107238274) (.lf 116506640 120007842))) (.spC (.lf 158807694 165057329) (.lf 158807694 165057329))) (.spT (.spC (.spT (.lf 107475555 107475555) (.lf 116792027 120298696)) (.spT (.lf 107713953 107713953) (.lf 129872970 129872970))) (.spC (.lf 159735739 165675575) (.lf 160048333 165831872))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p0 c4_B0b_sub_85_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p2 c4_B0b_sub_85_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p4 c4_B0b_sub_85_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p6 c4_B0b_sub_85_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p8 c4_B0b_sub_85_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p10 c4_B0b_sub_85_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p12 c4_B0b_sub_85_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B0b_sub_85_p14 c4_B0b_sub_85_p15))))

private theorem c4_B0b_sub_86_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189815552 189815552) (.lf 203742198 215067165)) (.spT (.lf 190913550 190913550) (.lf 205337049 216462660))) (.spC (.lf 278803559 298833753) (.lf 278803559 298833753))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192034905 192034905) (.lf 206546909 217817091)) (.spT (.lf 193173331 193173331) (.lf 207759513 219029695))) (.spC (.lf 282641563 302736808) (.lf 282641563 302736808))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194324021 194324021) (.lf 209185614 220400251)) (.spT (.lf 195483268 195483268) (.lf 210414912 221629549))) (.spC (.lf 286100236 306261434) (.lf 287504064 307665262))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196648200 196648200) (.lf 238004563 238004563)) (.spT (.lf 197816581 197816581) (.lf 239514168 239514168))) (.spC (.spT (.lf 279360925 279360925) (.lf 290038685 310266738)) (.lf 291461839 311689891))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198986662 198986662) (.lf 241019479 241019479)) (.spT (.lf 200157079 200157079) (.lf 242519559 242519559))) (.spC (.spT (.lf 283052297 283052297) (.lf 294194359 314214460)) (.lf 295203354 315367598))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201326764 201326764) (.lf 244013725 244013725)) (.spT (.lf 202494884 202494884) (.lf 245501494 245501494))) (.spC (.spT (.lf 286700687 286700687) (.lf 298100940 318162477)) (.spT (.lf 288508104 288508104) (.lf 300144727 320206264)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203660796 203660796) (.lf 246982536 246982536)) (.spT (.lf 204824003 204824003) (.lf 248456644 248456644))) (.spC (.spT (.lf 290304276 290304276) (.lf 301900557 322027705)) (.spT (.lf 292089285 292089285) (.lf 303970395 324097543)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_86_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205984127 205984127) (.lf 249923703 249923703)) (.spT (.lf 207140887 207140887) (.lf 251383673 251383673))) (.spC (.spT (.lf 293863279 293863279) (.lf 306059131 325990385)) (.spT (.lf 295626459 295626459) (.lf 307556484 327787210)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_86 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 189815552 189815552) (.lf 203742198 215067165)) (.spT (.lf 190913550 190913550) (.lf 205337049 216462660))) (.spC (.lf 278803559 298833753) (.lf 278803559 298833753))) (.spT (.spC (.spT (.lf 192034905 192034905) (.lf 206546909 217817091)) (.spT (.lf 193173331 193173331) (.lf 207759513 219029695))) (.spC (.lf 282641563 302736808) (.lf 282641563 302736808)))) (.spC (.spT (.spC (.spT (.lf 194324021 194324021) (.lf 209185614 220400251)) (.spT (.lf 195483268 195483268) (.lf 210414912 221629549))) (.spC (.lf 286100236 306261434) (.lf 287504064 307665262))) (.spT (.spC (.spT (.lf 196648200 196648200) (.lf 238004563 238004563)) (.spT (.lf 197816581 197816581) (.lf 239514168 239514168))) (.spC (.spT (.lf 279360925 279360925) (.lf 290038685 310266738)) (.lf 291461839 311689891))))) (.spC (.spC (.spT (.spC (.spT (.lf 198986662 198986662) (.lf 241019479 241019479)) (.spT (.lf 200157079 200157079) (.lf 242519559 242519559))) (.spC (.spT (.lf 283052297 283052297) (.lf 294194359 314214460)) (.lf 295203354 315367598))) (.spT (.spC (.spT (.lf 201326764 201326764) (.lf 244013725 244013725)) (.spT (.lf 202494884 202494884) (.lf 245501494 245501494))) (.spC (.spT (.lf 286700687 286700687) (.lf 298100940 318162477)) (.spT (.lf 288508104 288508104) (.lf 300144727 320206264))))) (.spC (.spT (.spC (.spT (.lf 203660796 203660796) (.lf 246982536 246982536)) (.spT (.lf 204824003 204824003) (.lf 248456644 248456644))) (.spC (.spT (.lf 290304276 290304276) (.lf 301900557 322027705)) (.spT (.lf 292089285 292089285) (.lf 303970395 324097543)))) (.spT (.spC (.spT (.lf 205984127 205984127) (.lf 249923703 249923703)) (.spT (.lf 207140887 207140887) (.lf 251383673 251383673))) (.spC (.spT (.lf 293863279 293863279) (.lf 306059131 325990385)) (.spT (.lf 295626459 295626459) (.lf 307556484 327787210))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B0b_sub_86_p0 c4_B0b_sub_86_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B0b_sub_86_p2 c4_B0b_sub_86_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B0b_sub_86_p4 c4_B0b_sub_86_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B0b_sub_86_p6 c4_B0b_sub_86_p7)))

private theorem c4_B0b_sub_87_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 351881599 383218111) (.lf 351881599 383218111)) (.lf 424684689 469671779)) (.spT (.spC (.lf 357978739 389204461) (.lf 357978739 389204461)) (.lf 431578243 476676122))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_87_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 495322787 557913239) (.lf 530554952 601435325)) (.spT (.lf 503602519 564729804) (.lf 539423619 611086521))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_87_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 363234216 394470785) (.lf 438386122 483713674)) (.spT (.lf 368775682 399904767) (.lf 445074099 490509137))) (.spC (.spT (.lf 512057819 574896765) (.lf 548480341 619889293)) (.spT (.lf 520105879 583348911) (.lf 557100858 629048591)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_87_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 374055410 405519156) (.lf 451446184 497017623)) (.spT (.lf 379209717 410576661) (.lf 457666899 503744565))) (.spC (.spT (.lf 527540918 590882067) (.lf 565064749 637235035)) (.spT (.lf 535337089 598547758) (.lf 573415459 645585745)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_87_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383795798 415609545) (.lf 464202261 510107863)) (.spT (.lf 388892939 420618614) (.lf 470367269 516371951))) (.spC (.spT (.lf 542714477 606298129) (.lf 581317598 653984339)) (.spT (.lf 550192826 613651318) (.lf 589327880 661994620)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_87 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 351881599 383218111) (.lf 351881599 383218111)) (.lf 424684689 469671779)) (.spT (.spC (.lf 357978739 389204461) (.lf 357978739 389204461)) (.lf 431578243 476676122))) (.spC (.spT (.lf 495322787 557913239) (.lf 530554952 601435325)) (.spT (.lf 503602519 564729804) (.lf 539423619 611086521)))) (.spT (.spC (.spT (.lf 363234216 394470785) (.lf 438386122 483713674)) (.spT (.lf 368775682 399904767) (.lf 445074099 490509137))) (.spC (.spT (.lf 512057819 574896765) (.lf 548480341 619889293)) (.spT (.lf 520105879 583348911) (.lf 557100858 629048591))))) (.spC (.spT (.spC (.spT (.lf 374055410 405519156) (.lf 451446184 497017623)) (.spT (.lf 379209717 410576661) (.lf 457666899 503744565))) (.spC (.spT (.lf 527540918 590882067) (.lf 565064749 637235035)) (.spT (.lf 535337089 598547758) (.lf 573415459 645585745)))) (.spT (.spC (.spT (.lf 383795798 415609545) (.lf 464202261 510107863)) (.spT (.lf 388892939 420618614) (.lf 470367269 516371951))) (.spC (.spT (.lf 542714477 606298129) (.lf 581317598 653984339)) (.spT (.lf 550192826 613651318) (.lf 589327880 661994620)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0b_sub_87_p0 c4_B0b_sub_87_p1) c4_B0b_sub_87_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B0b_sub_87_p3 c4_B0b_sub_87_p4))

private theorem c4_B0b_sub_88_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 674892072 788118662) (.lf 674892072 788118662)) (.spC (.lf 808132567 976393275) (.lf 808132567 976393275))) (.spT (.spC (.lf 697543187 812785257) (.lf 697543187 812785257)) (.lf 837051824 1007797330))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_88_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 937915911 1170038471) (.lf 1004629595 1272071164)) (.spT (.lf 973671824 1207596613) (.lf 1038583279 1309020762))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_88_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 718364095 834783270) (.lf 718364095 834783270)) (.lf 862036914 1034071373)) (.spT (.spC (.lf 739000607 855448858) (.lf 739000607 855448858)) (.lf 886800728 1058872681))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_88_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1003170396 1238268645) (.lf 1070048422 1342765561)) (.spT (.lf 1028722380 1269128409) (.lf 1101895101 1376735352))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_88 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 674892072 788118662) (.lf 674892072 788118662)) (.spC (.lf 808132567 976393275) (.lf 808132567 976393275))) (.spT (.spC (.lf 697543187 812785257) (.lf 697543187 812785257)) (.lf 837051824 1007797330))) (.spC (.spT (.lf 937915911 1170038471) (.lf 1004629595 1272071164)) (.spT (.lf 973671824 1207596613) (.lf 1038583279 1309020762)))) (.spT (.spC (.spT (.spC (.lf 718364095 834783270) (.lf 718364095 834783270)) (.lf 862036914 1034071373)) (.spT (.spC (.lf 739000607 855448858) (.lf 739000607 855448858)) (.lf 886800728 1058872681))) (.spC (.spT (.lf 1003170396 1238268645) (.lf 1070048422 1342765561)) (.spT (.lf 1028722380 1269128409) (.lf 1101895101 1376735352))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_88_p0 c4_B0b_sub_88_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_88_p2 c4_B0b_sub_88_p3))

private theorem c4_B0b_sub_89_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1191899642 1582815989) (.lf 1250517657 1690282350)) (.lf 1271628680 1708909723)) (.spC (.lf 1510738347 2170826124) (.lf 1510738347 2170826124))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_89_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1332791692 1779031113) (.lf 1351266032 1797505454)) (.spC (.lf 1605350243 2271026029) (.lf 1605350243 2271026029))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_89_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1739334044 2667501404) (.lf 1739334044 2667501404)) (.spC (.lf 1959457233 3223222240) (.lf 1959457233 3223222240))) (.spT (.spC (.lf 1837324695 2767982481) (.lf 1837324695 2767982481)) (.spC (.lf 2069849189 3328328394) (.lf 2094105235 3348541765)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_89 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1191899642 1582815989) (.lf 1250517657 1690282350)) (.lf 1271628680 1708909723)) (.spC (.lf 1510738347 2170826124) (.lf 1510738347 2170826124))) (.spT (.spC (.lf 1332791692 1779031113) (.lf 1351266032 1797505454)) (.spC (.lf 1605350243 2271026029) (.lf 1605350243 2271026029)))) (.spC (.spT (.spC (.lf 1739334044 2667501404) (.lf 1739334044 2667501404)) (.spC (.lf 1959457233 3223222240) (.lf 1959457233 3223222240))) (.spT (.spC (.lf 1837324695 2767982481) (.lf 1837324695 2767982481)) (.spC (.lf 2069849189 3328328394) (.lf 2094105235 3348541765))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B0b_sub_89_p0 c4_B0b_sub_89_p1) c4_B0b_sub_89_p2)

theorem c4_B0b_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101676856 101676856) (.lf 109552092 113347144)) (.spT (.lf 101774433 101774433) (.lf 109712569 113507621))) (.spC (.lf 147744565 153710223) (.lf 147744565 153710223))) (.spT (.spC (.spT (.lf 101885316 101885316) (.lf 109873464 113610253)) (.spT (.lf 102008191 102008191) (.lf 110088271 113825059))) (.spC (.lf 148322821 154796913) (.lf 148322821 154796913)))) (.spC (.spT (.spC (.spT (.lf 102141898 102141898) (.lf 110303345 113977732)) (.spT (.lf 102285410 102285410) (.lf 110465238 114139626))) (.spC (.lf 149048833 155403620) (.lf 149048833 155403620))) (.spT (.spC (.spT (.lf 102437813 102437813) (.lf 110658492 114366064)) (.spT (.lf 102598295 102598295) (.lf 110820352 114527924))) (.spC (.lf 149705114 156066598) (.lf 149705114 156066598))))) (.spC (.spC (.spT (.spC (.spT (.lf 102766128 102766128) (.lf 111090189 114727712)) (.spT (.lf 102940663 102940663) (.lf 111361273 114998796))) (.spC (.lf 150435833 156740222) (.lf 150435833 156740222))) (.spT (.spC (.spT (.lf 103121315 103121315) (.lf 111578855 115166512)) (.spT (.lf 103307558 103307558) (.lf 111742221 115438789))) (.spC (.lf 151611511 157472739) (.lf 151611511 157472739)))) (.spC (.spT (.spC (.spT (.lf 103498920 103498920) (.lf 112015709 115642129)) (.spT (.lf 103694973 103694973) (.lf 112289452 115861123))) (.spC (.lf 152428275 158231017) (.lf 152428275 158231017))) (.spT (.spC (.spT (.lf 103895329 103895329) (.lf 112454234 116075057)) (.spT (.lf 104099638 104099638) (.lf 112784334 116350141))) (.spC (.lf 153174741 158982543) (.lf 153174741 158982543)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 104307581 104307581) (.lf 112950563 116608094)) (.spT (.lf 104518868 104518868) (.lf 113282445 116829348))) (.spC (.lf 154001481 160269206) (.lf 154001481 160269206))) (.spT (.spC (.spT (.lf 104733235 104733235) (.lf 113503700 117097008)) (.spT (.lf 104950442 104950442) (.lf 113781351 117319129))) (.spC (.lf 154604226 161008846) (.lf 154604226 161008846)))) (.spC (.spT (.spC (.spT (.lf 105170268 105170268) (.lf 114032996 117613333)) (.spT (.lf 105392512 105392512) (.lf 114311125 117835836))) (.spC (.lf 155587568 161804982) (.lf 155587568 161804982))) (.spT (.spC (.spT (.lf 105616989 105616989) (.lf 114632035 118095156)) (.spT (.lf 105843532 105843532) (.lf 114856144 118375293))) (.spC (.lf 156348759 162573914) (.lf 156348759 162573914))))) (.spC (.spC (.spT (.spC (.spT (.lf 106071984 106071984) (.lf 115149721 118673563)) (.spT (.lf 106302203 106302203) (.lf 115374403 118898246))) (.spC (.lf 157111236 163410322) (.lf 157111236 163410322))) (.spT (.spC (.spT (.lf 106534057 106534057) (.lf 115656465 119163741)) (.spT (.lf 106767427 106767427) (.lf 115995303 119446105))) (.spC (.lf 157956747 164197728) (.lf 157956747 164197728)))) (.spC (.spT (.spC (.spT (.lf 107002200 107002200) (.lf 116222754 119723957)) (.spT (.lf 107238274 107238274) (.lf 116506640 120007842))) (.spC (.lf 158807694 165057329) (.lf 158807694 165057329))) (.spT (.spC (.spT (.lf 107475555 107475555) (.lf 116792027 120298696)) (.spT (.lf 107713953 107713953) (.lf 129872970 129872970))) (.spC (.lf 159735739 165675575) (.lf 160048333 165831872))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 189815552 189815552) (.lf 203742198 215067165)) (.spT (.lf 190913550 190913550) (.lf 205337049 216462660))) (.spC (.lf 278803559 298833753) (.lf 278803559 298833753))) (.spT (.spC (.spT (.lf 192034905 192034905) (.lf 206546909 217817091)) (.spT (.lf 193173331 193173331) (.lf 207759513 219029695))) (.spC (.lf 282641563 302736808) (.lf 282641563 302736808)))) (.spC (.spT (.spC (.spT (.lf 194324021 194324021) (.lf 209185614 220400251)) (.spT (.lf 195483268 195483268) (.lf 210414912 221629549))) (.spC (.lf 286100236 306261434) (.lf 287504064 307665262))) (.spT (.spC (.spT (.lf 196648200 196648200) (.lf 238004563 238004563)) (.spT (.lf 197816581 197816581) (.lf 239514168 239514168))) (.spC (.spT (.lf 279360925 279360925) (.lf 290038685 310266738)) (.lf 291461839 311689891))))) (.spC (.spC (.spT (.spC (.spT (.lf 198986662 198986662) (.lf 241019479 241019479)) (.spT (.lf 200157079 200157079) (.lf 242519559 242519559))) (.spC (.spT (.lf 283052297 283052297) (.lf 294194359 314214460)) (.lf 295203354 315367598))) (.spT (.spC (.spT (.lf 201326764 201326764) (.lf 244013725 244013725)) (.spT (.lf 202494884 202494884) (.lf 245501494 245501494))) (.spC (.spT (.lf 286700687 286700687) (.lf 298100940 318162477)) (.spT (.lf 288508104 288508104) (.lf 300144727 320206264))))) (.spC (.spT (.spC (.spT (.lf 203660796 203660796) (.lf 246982536 246982536)) (.spT (.lf 204824003 204824003) (.lf 248456644 248456644))) (.spC (.spT (.lf 290304276 290304276) (.lf 301900557 322027705)) (.spT (.lf 292089285 292089285) (.lf 303970395 324097543)))) (.spT (.spC (.spT (.lf 205984127 205984127) (.lf 249923703 249923703)) (.spT (.lf 207140887 207140887) (.lf 251383673 251383673))) (.spC (.spT (.lf 293863279 293863279) (.lf 306059131 325990385)) (.spT (.lf 295626459 295626459) (.lf 307556484 327787210))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 351881599 383218111) (.lf 351881599 383218111)) (.lf 424684689 469671779)) (.spT (.spC (.lf 357978739 389204461) (.lf 357978739 389204461)) (.lf 431578243 476676122))) (.spC (.spT (.lf 495322787 557913239) (.lf 530554952 601435325)) (.spT (.lf 503602519 564729804) (.lf 539423619 611086521)))) (.spT (.spC (.spT (.lf 363234216 394470785) (.lf 438386122 483713674)) (.spT (.lf 368775682 399904767) (.lf 445074099 490509137))) (.spC (.spT (.lf 512057819 574896765) (.lf 548480341 619889293)) (.spT (.lf 520105879 583348911) (.lf 557100858 629048591))))) (.spC (.spT (.spC (.spT (.lf 374055410 405519156) (.lf 451446184 497017623)) (.spT (.lf 379209717 410576661) (.lf 457666899 503744565))) (.spC (.spT (.lf 527540918 590882067) (.lf 565064749 637235035)) (.spT (.lf 535337089 598547758) (.lf 573415459 645585745)))) (.spT (.spC (.spT (.lf 383795798 415609545) (.lf 464202261 510107863)) (.spT (.lf 388892939 420618614) (.lf 470367269 516371951))) (.spC (.spT (.lf 542714477 606298129) (.lf 581317598 653984339)) (.spT (.lf 550192826 613651318) (.lf 589327880 661994620)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 674892072 788118662) (.lf 674892072 788118662)) (.spC (.lf 808132567 976393275) (.lf 808132567 976393275))) (.spT (.spC (.lf 697543187 812785257) (.lf 697543187 812785257)) (.lf 837051824 1007797330))) (.spC (.spT (.lf 937915911 1170038471) (.lf 1004629595 1272071164)) (.spT (.lf 973671824 1207596613) (.lf 1038583279 1309020762)))) (.spT (.spC (.spT (.spC (.lf 718364095 834783270) (.lf 718364095 834783270)) (.lf 862036914 1034071373)) (.spT (.spC (.lf 739000607 855448858) (.lf 739000607 855448858)) (.lf 886800728 1058872681))) (.spC (.spT (.lf 1003170396 1238268645) (.lf 1070048422 1342765561)) (.spT (.lf 1028722380 1269128409) (.lf 1101895101 1376735352))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1191899642 1582815989) (.lf 1250517657 1690282350)) (.lf 1271628680 1708909723)) (.spC (.lf 1510738347 2170826124) (.lf 1510738347 2170826124))) (.spT (.spC (.lf 1332791692 1779031113) (.lf 1351266032 1797505454)) (.spC (.lf 1605350243 2271026029) (.lf 1605350243 2271026029)))) (.spC (.spT (.spC (.lf 1739334044 2667501404) (.lf 1739334044 2667501404)) (.spC (.lf 1959457233 3223222240) (.lf 1959457233 3223222240))) (.spT (.spC (.lf 1837324695 2767982481) (.lf 1837324695 2767982481)) (.spC (.lf 2069849189 3328328394) (.lf 2094105235 3348541765))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0b_sub_85, c4_B0b_sub_86, c4_B0b_sub_87, c4_B0b_sub_88, c4_B0b_sub_89, c4_B0b_bot_s1_0⟩
