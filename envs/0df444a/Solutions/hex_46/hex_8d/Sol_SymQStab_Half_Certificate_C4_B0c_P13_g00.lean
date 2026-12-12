-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P13_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:27.681575+00:00
-- url     : https://prove2.me/submissions/b327bd7b-d66c-4fc2-868d-0705b1f34dc0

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_209_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110888726 110888726) (.lf 120772501 122195235)) (.spT (.lf 110538172 110538172) (.lf 120478221 121783243))) (.lf 164432503 164432503)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110201373 110201373) (.lf 120141967 121390628)) (.spT (.lf 109878065 109878065) (.lf 119791358 120981584))) (.lf 163431957 163431957)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109567994 109567994) (.lf 119481218 120630988)) (.spT (.lf 109270921 109270921) (.lf 119131857 120281628))) (.lf 162510815 162510815)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108986619 108986619) (.lf 118898951 119971484)) (.spT (.lf 108714872 108714872) (.lf 118609236 119623826))) (.lf 161666225 161666225)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108455475 108455475) (.lf 118399056 119376964)) (.spT (.lf 108208236 108208236) (.lf 118053533 119031441))) (.lf 160895625 160895625)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107972973 107972973) (.lf 117823185 118781239)) (.spT (.lf 107749513 107749513) (.lf 117593734 118494425))) (.lf 160196721 160196721)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107537693 107537693) (.lf 117364057 118188135)) (.spT (.lf 107337362 107337362) (.lf 117249778 118016717))) (.lf 159567462 159567462)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107148375 107148375) (.lf 117020887 117710745)) (.spT (.lf 106970599 106970599) (.lf 116906942 117539829))) (.lf 159006034 159006034)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106803907 106803907) (.lf 116673080 117356580)) (.spT (.lf 106648182 106648182) (.lf 116559252 117128925))) (.lf 158510838 158510838)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106503316 106503316) (.lf 116445425 116995191)) (.spT (.lf 106369208 106369208) (.lf 116331820 116824783))) (.lf 158080482 158080482)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106245765 106245765) (.lf 116177292 116670737)) (.spT (.lf 106132902 106132902) (.lf 116064169 116501053))) (.lf 157713767 157713767)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106030541 106030541) (.lf 115991447 116351529)) (.spT (.lf 105938614 105938614) (.lf 115878284 116238367))) (.lf 157409683 157409683)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p12 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105857056 105857056) (.lf 115822586 116162961)) (.spT (.lf 105785813 105785813) (.lf 115766059 116049908))) (.lf 157167399 157167399)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p13 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105724837 105724837) (.lf 115709533 115926937)) (.spT (.lf 105674086 105674086) (.lf 115709533 115870466))) (.lf 156986256 156986256)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p14 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105633526 105633526) (.lf 115653062 115793905)) (.spT (.lf 105603130 105603130) (.lf 115653062 115737434))) (.lf 156865764 156865764)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_209_p15 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105582878 105582878) (.lf 115653062 115717442)) (.spT (.lf 105572755 105572755) (.lf 115653062 115660971))) (.lf 156805600 156805600)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_209 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110888726 110888726) (.lf 120772501 122195235)) (.spT (.lf 110538172 110538172) (.lf 120478221 121783243))) (.lf 164432503 164432503)) (.spT (.spC (.spT (.lf 110201373 110201373) (.lf 120141967 121390628)) (.spT (.lf 109878065 109878065) (.lf 119791358 120981584))) (.lf 163431957 163431957))) (.spC (.spT (.spC (.spT (.lf 109567994 109567994) (.lf 119481218 120630988)) (.spT (.lf 109270921 109270921) (.lf 119131857 120281628))) (.lf 162510815 162510815)) (.spT (.spC (.spT (.lf 108986619 108986619) (.lf 118898951 119971484)) (.spT (.lf 108714872 108714872) (.lf 118609236 119623826))) (.lf 161666225 161666225)))) (.spC (.spC (.spT (.spC (.spT (.lf 108455475 108455475) (.lf 118399056 119376964)) (.spT (.lf 108208236 108208236) (.lf 118053533 119031441))) (.lf 160895625 160895625)) (.spT (.spC (.spT (.lf 107972973 107972973) (.lf 117823185 118781239)) (.spT (.lf 107749513 107749513) (.lf 117593734 118494425))) (.lf 160196721 160196721))) (.spC (.spT (.spC (.spT (.lf 107537693 107537693) (.lf 117364057 118188135)) (.spT (.lf 107337362 107337362) (.lf 117249778 118016717))) (.lf 159567462 159567462)) (.spT (.spC (.spT (.lf 107148375 107148375) (.lf 117020887 117710745)) (.spT (.lf 106970599 106970599) (.lf 116906942 117539829))) (.lf 159006034 159006034))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106803907 106803907) (.lf 116673080 117356580)) (.spT (.lf 106648182 106648182) (.lf 116559252 117128925))) (.lf 158510838 158510838)) (.spT (.spC (.spT (.lf 106503316 106503316) (.lf 116445425 116995191)) (.spT (.lf 106369208 106369208) (.lf 116331820 116824783))) (.lf 158080482 158080482))) (.spC (.spT (.spC (.spT (.lf 106245765 106245765) (.lf 116177292 116670737)) (.spT (.lf 106132902 106132902) (.lf 116064169 116501053))) (.lf 157713767 157713767)) (.spT (.spC (.spT (.lf 106030541 106030541) (.lf 115991447 116351529)) (.spT (.lf 105938614 105938614) (.lf 115878284 116238367))) (.lf 157409683 157409683)))) (.spC (.spC (.spT (.spC (.spT (.lf 105857056 105857056) (.lf 115822586 116162961)) (.spT (.lf 105785813 105785813) (.lf 115766059 116049908))) (.lf 157167399 157167399)) (.spT (.spC (.spT (.lf 105724837 105724837) (.lf 115709533 115926937)) (.spT (.lf 105674086 105674086) (.lf 115709533 115870466))) (.lf 156986256 156986256))) (.spC (.spT (.spC (.spT (.lf 105633526 105633526) (.lf 115653062 115793905)) (.spT (.lf 105603130 105603130) (.lf 115653062 115737434))) (.lf 156865764 156865764)) (.spT (.spC (.spT (.lf 105582878 105582878) (.lf 115653062 115717442)) (.spT (.lf 105572755 105572755) (.lf 115653062 115660971))) (.lf 156805600 156805600)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p0 c4_B0c_sub_209_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p2 c4_B0c_sub_209_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p4 c4_B0c_sub_209_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p6 c4_B0c_sub_209_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p8 c4_B0c_sub_209_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p10 c4_B0c_sub_209_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p12 c4_B0c_sub_209_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0c_sub_209_p14 c4_B0c_sub_209_p15))))

private theorem c4_B0c_sub_210_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207409135 207409135) (.lf 226677543 230084625)) (.spT (.lf 206147084 206147084) (.lf 225350650 228536583))) (.lf 313873439 313873439)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204985188 204985188) (.lf 224255212 227150781)) (.spT (.lf 203919853 203919853) (.lf 223162350 225839347))) (.lf 310344520 310344520)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202947848 202947848) (.lf 222217193 224640123)) (.spT (.lf 202066275 202066275) (.lf 221459880 223558247))) (.lf 307392378 307392378)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201272551 201272551) (.lf 220489139 222618392)) (.spT (.lf 200564386 200564386) (.lf 220059336 221758786))) (.lf 304981736 304981736)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199939764 199939764) (.lf 219327398 220952505)) (.spT (.lf 199396928 199396928) (.lf 218899859 220204312))) (.lf 303084695 303084695)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198934368 198934368) (.lf 218578840 219697805)) (.spT (.lf 198550808 198550808) (.lf 218152760 219058686))) (.lf 301679862 301679862)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198245200 198245200) (.lf 217941587 218596896)) (.spT (.lf 198016712 198016712) (.lf 217835274 218277958))) (.lf 300751709 300751709)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_210_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197864729 197864729) (.lf 217729013 218005813)) (.spT (.lf 197788839 197788839) (.lf 217729013 217793291))) (.lf 300290126 300290126)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_210 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 207409135 207409135) (.lf 226677543 230084625)) (.spT (.lf 206147084 206147084) (.lf 225350650 228536583))) (.lf 313873439 313873439)) (.spT (.spC (.spT (.lf 204985188 204985188) (.lf 224255212 227150781)) (.spT (.lf 203919853 203919853) (.lf 223162350 225839347))) (.lf 310344520 310344520))) (.spC (.spT (.spC (.spT (.lf 202947848 202947848) (.lf 222217193 224640123)) (.spT (.lf 202066275 202066275) (.lf 221459880 223558247))) (.lf 307392378 307392378)) (.spT (.spC (.spT (.lf 201272551 201272551) (.lf 220489139 222618392)) (.spT (.lf 200564386 200564386) (.lf 220059336 221758786))) (.lf 304981736 304981736)))) (.spC (.spC (.spT (.spC (.spT (.lf 199939764 199939764) (.lf 219327398 220952505)) (.spT (.lf 199396928 199396928) (.lf 218899859 220204312))) (.lf 303084695 303084695)) (.spT (.spC (.spT (.lf 198934368 198934368) (.lf 218578840 219697805)) (.spT (.lf 198550808 198550808) (.lf 218152760 219058686))) (.lf 301679862 301679862))) (.spC (.spT (.spC (.spT (.lf 198245200 198245200) (.lf 217941587 218596896)) (.spT (.lf 198016712 198016712) (.lf 217835274 218277958))) (.lf 300751709 300751709)) (.spT (.spC (.spT (.lf 197864729 197864729) (.lf 217729013 218005813)) (.spT (.lf 197788839 197788839) (.lf 217729013 217793291))) (.lf 300290126 300290126))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B0c_sub_210_p0 c4_B0c_sub_210_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B0c_sub_210_p2 c4_B0c_sub_210_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B0c_sub_210_p4 c4_B0c_sub_210_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B0c_sub_210_p6 c4_B0c_sub_210_p7)))

private theorem c4_B0c_sub_211_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393781854 401513055) (.lf 435456392 444888594)) (.spT (.lf 390789781 397053516) (.lf 431216310 439164484))) (.spC (.lf 594993392 611194021) (.lf 594993392 611194021))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_211_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 386641520 392431259) (.lf 427560384 434185203)) (.spT (.lf 384006183 388552655) (.lf 424646146 430022006))) (.spC (.lf 588904620 599078807) (.lf 588904620 599078807))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_211_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382350195 385584048) (.lf 422814902 426874565)) (.spT (.lf 381045245 383661854) (.lf 421371848 423988457))) (.lf 583220212 589449731)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_211_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 380488706 381482885) (.lf 420756410 422572378)) (.spT (.lf 380488706 381071388) (.lf 420756410 421339091))) (.lf 581514890 583330858)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_211 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 393781854 401513055) (.lf 435456392 444888594)) (.spT (.lf 390789781 397053516) (.lf 431216310 439164484))) (.spC (.lf 594993392 611194021) (.lf 594993392 611194021))) (.spT (.spC (.spT (.lf 386641520 392431259) (.lf 427560384 434185203)) (.spT (.lf 384006183 388552655) (.lf 424646146 430022006))) (.spC (.lf 588904620 599078807) (.lf 588904620 599078807)))) (.spC (.spT (.spC (.spT (.lf 382350195 385584048) (.lf 422814902 426874565)) (.spT (.lf 381045245 383661854) (.lf 421371848 423988457))) (.lf 583220212 589449731)) (.spT (.spC (.spT (.lf 380488706 381482885) (.lf 420756410 422572378)) (.spT (.lf 380488706 381071388) (.lf 420756410 421339091))) (.lf 581514890 583330858)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B0c_sub_211_p0 c4_B0c_sub_211_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B0c_sub_211_p2 c4_B0c_sub_211_p3))

private theorem c4_B0c_sub_212_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 759386419 782385600) (.lf 916500851 949319684)) (.spT (.lf 747450298 763181666) (.lf 904043558 926232379))) (.spC (.spT (.lf 1072039289 1117458420) (.lf 1148293129 1198197780)) (.spT (.lf 1057332880 1088298184) (.lf 1134914957 1168096892)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_212_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 741862463 751443983) (.lf 898887347 911673457)) (.spT (.lf 740417745 742813122) (.lf 897136836 901131387))) (.spC (.spT (.lf 1050188983 1069687823) (.lf 1127246875 1146745714)) (.spT (.lf 1052390637 1056490786) (.lf 1127246875 1133548678)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_212 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 759386419 782385600) (.lf 916500851 949319684)) (.spT (.lf 747450298 763181666) (.lf 904043558 926232379))) (.spC (.spT (.lf 1072039289 1117458420) (.lf 1148293129 1198197780)) (.spT (.lf 1057332880 1088298184) (.lf 1134914957 1168096892)))) (.spT (.spC (.spT (.lf 741862463 751443983) (.lf 898887347 911673457)) (.spT (.lf 740417745 742813122) (.lf 897136836 901131387))) (.spC (.spT (.lf 1050188983 1069687823) (.lf 1127246875 1146745714)) (.spT (.lf 1052390637 1056490786) (.lf 1127246875 1133548678))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B0c_sub_212_p0 c4_B0c_sub_212_p1)

private theorem c4_B0c_sub_213_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1433153322 1497938886) (.lf 1433153322 1497938886)) (.lf 1709942591 1802407081)) (.spT (.lf 1420517809 1441150597) (.lf 1699738817 1731052191))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_213_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1970814901 2093366574) (.lf 1970814901 2093366574)) (.spC (.lf 2225043206 2405636305) (.lf 2216654598 2367887569))) (.spT (.lf 1965965733 2005075117) (.lf 2216439786 2263727915))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_213 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1433153322 1497938886) (.lf 1433153322 1497938886)) (.lf 1709942591 1802407081)) (.spT (.lf 1420517809 1441150597) (.lf 1699738817 1731052191))) (.spC (.spT (.spC (.lf 1970814901 2093366574) (.lf 1970814901 2093366574)) (.spC (.lf 2225043206 2405636305) (.lf 2216654598 2367887569))) (.spT (.lf 1965965733 2005075117) (.lf 2216439786 2263727915)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_213_p0 c4_B0c_sub_213_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 110888726 110888726) (.lf 120772501 122195235)) (.spT (.lf 110538172 110538172) (.lf 120478221 121783243))) (.lf 164432503 164432503)) (.spT (.spC (.spT (.lf 110201373 110201373) (.lf 120141967 121390628)) (.spT (.lf 109878065 109878065) (.lf 119791358 120981584))) (.lf 163431957 163431957))) (.spC (.spT (.spC (.spT (.lf 109567994 109567994) (.lf 119481218 120630988)) (.spT (.lf 109270921 109270921) (.lf 119131857 120281628))) (.lf 162510815 162510815)) (.spT (.spC (.spT (.lf 108986619 108986619) (.lf 118898951 119971484)) (.spT (.lf 108714872 108714872) (.lf 118609236 119623826))) (.lf 161666225 161666225)))) (.spC (.spC (.spT (.spC (.spT (.lf 108455475 108455475) (.lf 118399056 119376964)) (.spT (.lf 108208236 108208236) (.lf 118053533 119031441))) (.lf 160895625 160895625)) (.spT (.spC (.spT (.lf 107972973 107972973) (.lf 117823185 118781239)) (.spT (.lf 107749513 107749513) (.lf 117593734 118494425))) (.lf 160196721 160196721))) (.spC (.spT (.spC (.spT (.lf 107537693 107537693) (.lf 117364057 118188135)) (.spT (.lf 107337362 107337362) (.lf 117249778 118016717))) (.lf 159567462 159567462)) (.spT (.spC (.spT (.lf 107148375 107148375) (.lf 117020887 117710745)) (.spT (.lf 106970599 106970599) (.lf 116906942 117539829))) (.lf 159006034 159006034))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106803907 106803907) (.lf 116673080 117356580)) (.spT (.lf 106648182 106648182) (.lf 116559252 117128925))) (.lf 158510838 158510838)) (.spT (.spC (.spT (.lf 106503316 106503316) (.lf 116445425 116995191)) (.spT (.lf 106369208 106369208) (.lf 116331820 116824783))) (.lf 158080482 158080482))) (.spC (.spT (.spC (.spT (.lf 106245765 106245765) (.lf 116177292 116670737)) (.spT (.lf 106132902 106132902) (.lf 116064169 116501053))) (.lf 157713767 157713767)) (.spT (.spC (.spT (.lf 106030541 106030541) (.lf 115991447 116351529)) (.spT (.lf 105938614 105938614) (.lf 115878284 116238367))) (.lf 157409683 157409683)))) (.spC (.spC (.spT (.spC (.spT (.lf 105857056 105857056) (.lf 115822586 116162961)) (.spT (.lf 105785813 105785813) (.lf 115766059 116049908))) (.lf 157167399 157167399)) (.spT (.spC (.spT (.lf 105724837 105724837) (.lf 115709533 115926937)) (.spT (.lf 105674086 105674086) (.lf 115709533 115870466))) (.lf 156986256 156986256))) (.spC (.spT (.spC (.spT (.lf 105633526 105633526) (.lf 115653062 115793905)) (.spT (.lf 105603130 105603130) (.lf 115653062 115737434))) (.lf 156865764 156865764)) (.spT (.spC (.spT (.lf 105582878 105582878) (.lf 115653062 115717442)) (.spT (.lf 105572755 105572755) (.lf 115653062 115660971))) (.lf 156805600 156805600)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 207409135 207409135) (.lf 226677543 230084625)) (.spT (.lf 206147084 206147084) (.lf 225350650 228536583))) (.lf 313873439 313873439)) (.spT (.spC (.spT (.lf 204985188 204985188) (.lf 224255212 227150781)) (.spT (.lf 203919853 203919853) (.lf 223162350 225839347))) (.lf 310344520 310344520))) (.spC (.spT (.spC (.spT (.lf 202947848 202947848) (.lf 222217193 224640123)) (.spT (.lf 202066275 202066275) (.lf 221459880 223558247))) (.lf 307392378 307392378)) (.spT (.spC (.spT (.lf 201272551 201272551) (.lf 220489139 222618392)) (.spT (.lf 200564386 200564386) (.lf 220059336 221758786))) (.lf 304981736 304981736)))) (.spC (.spC (.spT (.spC (.spT (.lf 199939764 199939764) (.lf 219327398 220952505)) (.spT (.lf 199396928 199396928) (.lf 218899859 220204312))) (.lf 303084695 303084695)) (.spT (.spC (.spT (.lf 198934368 198934368) (.lf 218578840 219697805)) (.spT (.lf 198550808 198550808) (.lf 218152760 219058686))) (.lf 301679862 301679862))) (.spC (.spT (.spC (.spT (.lf 198245200 198245200) (.lf 217941587 218596896)) (.spT (.lf 198016712 198016712) (.lf 217835274 218277958))) (.lf 300751709 300751709)) (.spT (.spC (.spT (.lf 197864729 197864729) (.lf 217729013 218005813)) (.spT (.lf 197788839 197788839) (.lf 217729013 217793291))) (.lf 300290126 300290126))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 393781854 401513055) (.lf 435456392 444888594)) (.spT (.lf 390789781 397053516) (.lf 431216310 439164484))) (.spC (.lf 594993392 611194021) (.lf 594993392 611194021))) (.spT (.spC (.spT (.lf 386641520 392431259) (.lf 427560384 434185203)) (.spT (.lf 384006183 388552655) (.lf 424646146 430022006))) (.spC (.lf 588904620 599078807) (.lf 588904620 599078807)))) (.spC (.spT (.spC (.spT (.lf 382350195 385584048) (.lf 422814902 426874565)) (.spT (.lf 381045245 383661854) (.lf 421371848 423988457))) (.lf 583220212 589449731)) (.spT (.spC (.spT (.lf 380488706 381482885) (.lf 420756410 422572378)) (.spT (.lf 380488706 381071388) (.lf 420756410 421339091))) (.lf 581514890 583330858)))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 759386419 782385600) (.lf 916500851 949319684)) (.spT (.lf 747450298 763181666) (.lf 904043558 926232379))) (.spC (.spT (.lf 1072039289 1117458420) (.lf 1148293129 1198197780)) (.spT (.lf 1057332880 1088298184) (.lf 1134914957 1168096892)))) (.spT (.spC (.spT (.lf 741862463 751443983) (.lf 898887347 911673457)) (.spT (.lf 740417745 742813122) (.lf 897136836 901131387))) (.spC (.spT (.lf 1050188983 1069687823) (.lf 1127246875 1146745714)) (.spT (.lf 1052390637 1056490786) (.lf 1127246875 1133548678))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1433153322 1497938886) (.lf 1433153322 1497938886)) (.lf 1709942591 1802407081)) (.spT (.lf 1420517809 1441150597) (.lf 1699738817 1731052191))) (.spC (.spT (.spC (.lf 1970814901 2093366574) (.lf 1970814901 2093366574)) (.spC (.lf 2225043206 2405636305) (.lf 2216654598 2367887569))) (.spT (.lf 1965965733 2005075117) (.lf 2216439786 2263727915)))) = true) :=
  ⟨c4_B0c_sub_209, c4_B0c_sub_210, c4_B0c_sub_211, c4_B0c_sub_212, c4_B0c_sub_213⟩
