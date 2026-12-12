-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:00.205515+00:00
-- url     : https://prove2.me/submissions/0813efbb-b74b-4358-8236-673d8991150d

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_118_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13009936 13009936) (.lf 14015929 14486253)) (.spT (.lf 12998729 12998729) (.lf 14009078 14472552))) (.lf 19286041 19286041)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12987556 12987556) (.lf 13997445 14464635)) (.spT (.lf 12976418 12976418) (.lf 13990617 14450979))) (.lf 19265151 19265151)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24311412 24311412) (.lf 26343532 27258795)) (.spT (.lf 24291686 24291686) (.lf 26317819 27233082))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12965313 12965313) (.lf 13976961 14438517)) (.spT (.lf 12954243 12954243) (.lf 13963325 14431699))) (.lf 19244416 19244416)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12943206 12943206) (.lf 13958388 14416895)) (.spT (.lf 12932203 12932203) (.lf 13944797 14410099))) (.lf 19223836 19223836)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24272131 24272131) (.lf 26292143 27209542)) (.spT (.lf 24252745 24252745) (.lf 26279305 27196704))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12921233 12921233) (.lf 13937948 14402503)) (.spT (.lf 12910297 12910297) (.lf 13924376 14382146))) (.lf 19203408 19203408)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12899394 12899394) (.lf 13910765 14375396)) (.spT (.lf 12888524 12888524) (.lf 13903986 14361838))) (.lf 19183132 19183132)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24233526 24233526) (.lf 26266435 27183474)) (.spT (.lf 24214475 24214475) (.lf 26253622 27157848))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12877687 12877687) (.lf 13890434 14348725)) (.spT (.lf 12866882 12866882) (.lf 13883662 14341952))) (.lf 19163007 19163007)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12856111 12856111) (.lf 13876797 14328493)) (.spT (.lf 12845372 12845372) (.lf 13863278 14321733))) (.lf 19143030 19143030)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_118_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24195588 24195588) (.lf 26227972 27131847)) (.spT (.lf 24176865 24176865) (.lf 26215184 27106271))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_118 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13009936 13009936) (.lf 14015929 14486253)) (.spT (.lf 12998729 12998729) (.lf 14009078 14472552))) (.lf 19286041 19286041)) (.spT (.spC (.spT (.lf 12987556 12987556) (.lf 13997445 14464635)) (.spT (.lf 12976418 12976418) (.lf 13990617 14450979))) (.lf 19265151 19265151))) (.spC (.spT (.lf 24311412 24311412) (.lf 26343532 27258795)) (.spT (.lf 24291686 24291686) (.lf 26317819 27233082)))) (.spT (.spC (.spT (.spC (.spT (.lf 12965313 12965313) (.lf 13976961 14438517)) (.spT (.lf 12954243 12954243) (.lf 13963325 14431699))) (.lf 19244416 19244416)) (.spT (.spC (.spT (.lf 12943206 12943206) (.lf 13958388 14416895)) (.spT (.lf 12932203 12932203) (.lf 13944797 14410099))) (.lf 19223836 19223836))) (.spC (.spT (.lf 24272131 24272131) (.lf 26292143 27209542)) (.spT (.lf 24252745 24252745) (.lf 26279305 27196704))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12921233 12921233) (.lf 13937948 14402503)) (.spT (.lf 12910297 12910297) (.lf 13924376 14382146))) (.lf 19203408 19203408)) (.spT (.spC (.spT (.lf 12899394 12899394) (.lf 13910765 14375396)) (.spT (.lf 12888524 12888524) (.lf 13903986 14361838))) (.lf 19183132 19183132))) (.spC (.spT (.lf 24233526 24233526) (.lf 26266435 27183474)) (.spT (.lf 24214475 24214475) (.lf 26253622 27157848)))) (.spT (.spC (.spT (.spC (.spT (.lf 12877687 12877687) (.lf 13890434 14348725)) (.spT (.lf 12866882 12866882) (.lf 13883662 14341952))) (.lf 19163007 19163007)) (.spT (.spC (.spT (.lf 12856111 12856111) (.lf 13876797 14328493)) (.spT (.lf 12845372 12845372) (.lf 13863278 14321733))) (.lf 19143030 19143030))) (.spC (.spT (.lf 24195588 24195588) (.lf 26227972 27131847)) (.spT (.lf 24176865 24176865) (.lf 26215184 27106271)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩) (by decide +kernel) c4_B0d_sub_118_p0 c4_B0d_sub_118_p1) c4_B0d_sub_118_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B0d_sub_118_p3 c4_B0d_sub_118_p4) c4_B0d_sub_118_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B0d_sub_118_p6 c4_B0d_sub_118_p7) c4_B0d_sub_118_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B0d_sub_118_p9 c4_B0d_sub_118_p10) c4_B0d_sub_118_p11)))

private theorem c4_B0d_sub_119_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12834665 12834665) (.lf 13848440 14304794)) (.spT (.lf 12823991 12823991) (.lf 13848440 14298039))) (.lf 19123202 19123202)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12813348 12813348) (.lf 13828164 14283421)) (.spT (.lf 12802738 12802738) (.lf 13821419 14276676))) (.lf 19103520 19103520)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24158304 24158304) (.lf 26195884 27101925)) (.spT (.lf 24139905 24139905) (.lf 26183075 27076305))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12792160 12792160) (.lf 13807935 14263622)) (.spT (.lf 12781613 12781613) (.lf 13801196 14250144))) (.lf 19083984 19083984)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12771098 12771098) (.lf 13794450 14243480)) (.spT (.lf 12760614 12760614) (.lf 13780986 14230016))) (.lf 19064592 19064592)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24121665 24121665) (.lf 26170340 27063222)) (.spT (.lf 24103585 24103585) (.lf 26157555 27037652))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12750162 12750162) (.lf 13772777 14221051)) (.spT (.lf 12739741 12739741) (.lf 13759340 14207615))) (.lf 19045344 19045344)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12729351 12729351) (.lf 13752628 14199744)) (.spT (.lf 12718992 12718992) (.lf 13739198 14193029))) (.lf 19026238 19026238)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24085661 24085661) (.lf 26132011 27027045)) (.spT (.lf 24067894 24067894) (.lf 26119245 27001513))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12708664 12708664) (.lf 13732502 14179994)) (.spT (.lf 12698367 12698367) (.lf 13719092 14173289))) (.lf 19007273 19007273)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12688100 12688100) (.lf 13712399 14155157)) (.spT (.lf 12677864 12677864) (.lf 13705701 14148458))) (.lf 18988447 18988447)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_119_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24050281 24050281) (.lf 26106516 26988523)) (.spT (.lf 24032822 24032822) (.lf 26081021 26963028))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_119 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12834665 12834665) (.lf 13848440 14304794)) (.spT (.lf 12823991 12823991) (.lf 13848440 14298039))) (.lf 19123202 19123202)) (.spT (.spC (.spT (.lf 12813348 12813348) (.lf 13828164 14283421)) (.spT (.lf 12802738 12802738) (.lf 13821419 14276676))) (.lf 19103520 19103520))) (.spC (.spT (.lf 24158304 24158304) (.lf 26195884 27101925)) (.spT (.lf 24139905 24139905) (.lf 26183075 27076305)))) (.spT (.spC (.spT (.spC (.spT (.lf 12792160 12792160) (.lf 13807935 14263622)) (.spT (.lf 12781613 12781613) (.lf 13801196 14250144))) (.lf 19083984 19083984)) (.spT (.spC (.spT (.lf 12771098 12771098) (.lf 13794450 14243480)) (.spT (.lf 12760614 12760614) (.lf 13780986 14230016))) (.lf 19064592 19064592))) (.spC (.spT (.lf 24121665 24121665) (.lf 26170340 27063222)) (.spT (.lf 24103585 24103585) (.lf 26157555 27037652))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12750162 12750162) (.lf 13772777 14221051)) (.spT (.lf 12739741 12739741) (.lf 13759340 14207615))) (.lf 19045344 19045344)) (.spT (.spC (.spT (.lf 12729351 12729351) (.lf 13752628 14199744)) (.spT (.lf 12718992 12718992) (.lf 13739198 14193029))) (.lf 19026238 19026238))) (.spC (.spT (.lf 24085661 24085661) (.lf 26132011 27027045)) (.spT (.lf 24067894 24067894) (.lf 26119245 27001513)))) (.spT (.spC (.spT (.spC (.spT (.lf 12708664 12708664) (.lf 13732502 14179994)) (.spT (.lf 12698367 12698367) (.lf 13719092 14173289))) (.lf 19007273 19007273)) (.spT (.spC (.spT (.lf 12688100 12688100) (.lf 13712399 14155157)) (.spT (.lf 12677864 12677864) (.lf 13705701 14148458))) (.lf 18988447 18988447))) (.spC (.spT (.lf 24050281 24050281) (.lf 26106516 26988523)) (.spT (.lf 24032822 24032822) (.lf 26081021 26963028)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B0d_sub_119_p0 c4_B0d_sub_119_p1) c4_B0d_sub_119_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B0d_sub_119_p3 c4_B0d_sub_119_p4) c4_B0d_sub_119_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B0d_sub_119_p6 c4_B0d_sub_119_p7) c4_B0d_sub_119_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B0d_sub_119_p9 c4_B0d_sub_119_p10) c4_B0d_sub_119_p11)))

private theorem c4_B0d_sub_120_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12667658 12667658) (.lf 13692767 14133381)) (.spT (.lf 12657482 12657482) (.lf 13686074 14126688))) (.lf 18969761 18969761)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12647337 12647337) (.lf 13672719 14113462)) (.spT (.lf 12637221 12637221) (.lf 13666036 14106779))) (.lf 18951212 18951212)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24015516 24015516) (.lf 26069144 26943420)) (.spT (.lf 23998361 23998361) (.lf 26056422 26930697))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12627135 12627135) (.lf 13654553 14092588)) (.spT (.lf 12617079 12617079) (.lf 13647892 14085928))) (.lf 18932800 18932800)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12607053 12607053) (.lf 13636263 14081065)) (.spT (.lf 12597056 12597056) (.lf 13622985 14067787))) (.lf 18914523 18914523)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23981356 23981356) (.lf 26043699 26917710)) (.spT (.lf 23964501 23964501) (.lf 26030994 26905005))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12587089 12587089) (.lf 13622937 14053035)) (.spT (.lf 12577151 12577151) (.lf 13609672 14046402))) (.lf 18896381 18896381)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12567242 12567242) (.lf 13602962 14033191)) (.spT (.lf 12557362 12557362) (.lf 13589716 14026568))) (.lf 18878372 18878372)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23947793 23947793) (.lf 26005530 26879277)) (.spT (.lf 23931231 23931231) (.lf 25992844 26866591))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12547511 12547511) (.lf 13586515 14016460)) (.spT (.lf 12537689 12537689) (.lf 13573286 14003231))) (.lf 18860496 18860496)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12527895 12527895) (.lf 13560069 13996710)) (.spT (.lf 12518131 12518131) (.lf 13553461 13983493))) (.lf 18842751 18842751)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_120_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23914816 23914816) (.lf 25980140 26843356)) (.spT (.lf 23898545 23898545) (.lf 25967473 26830689))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_120 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12667658 12667658) (.lf 13692767 14133381)) (.spT (.lf 12657482 12657482) (.lf 13686074 14126688))) (.lf 18969761 18969761)) (.spT (.spC (.spT (.lf 12647337 12647337) (.lf 13672719 14113462)) (.spT (.lf 12637221 12637221) (.lf 13666036 14106779))) (.lf 18951212 18951212))) (.spC (.spT (.lf 24015516 24015516) (.lf 26069144 26943420)) (.spT (.lf 23998361 23998361) (.lf 26056422 26930697)))) (.spT (.spC (.spT (.spC (.spT (.lf 12627135 12627135) (.lf 13654553 14092588)) (.spT (.lf 12617079 12617079) (.lf 13647892 14085928))) (.lf 18932800 18932800)) (.spT (.spC (.spT (.lf 12607053 12607053) (.lf 13636263 14081065)) (.spT (.lf 12597056 12597056) (.lf 13622985 14067787))) (.lf 18914523 18914523))) (.spC (.spT (.lf 23981356 23981356) (.lf 26043699 26917710)) (.spT (.lf 23964501 23964501) (.lf 26030994 26905005))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12587089 12587089) (.lf 13622937 14053035)) (.spT (.lf 12577151 12577151) (.lf 13609672 14046402))) (.lf 18896381 18896381)) (.spT (.spC (.spT (.lf 12567242 12567242) (.lf 13602962 14033191)) (.spT (.lf 12557362 12557362) (.lf 13589716 14026568))) (.lf 18878372 18878372))) (.spC (.spT (.lf 23947793 23947793) (.lf 26005530 26879277)) (.spT (.lf 23931231 23931231) (.lf 25992844 26866591)))) (.spT (.spC (.spT (.spC (.spT (.lf 12547511 12547511) (.lf 13586515 14016460)) (.spT (.lf 12537689 12537689) (.lf 13573286 14003231))) (.lf 18860496 18860496)) (.spT (.spC (.spT (.lf 12527895 12527895) (.lf 13560069 13996710)) (.spT (.lf 12518131 12518131) (.lf 13553461 13983493))) (.lf 18842751 18842751))) (.spC (.spT (.lf 23914816 23914816) (.lf 25980140 26843356)) (.spT (.lf 23898545 23898545) (.lf 25967473 26830689)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B0d_sub_120_p0 c4_B0d_sub_120_p1) c4_B0d_sub_120_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B0d_sub_120_p3 c4_B0d_sub_120_p4) c4_B0d_sub_120_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B0d_sub_120_p6 c4_B0d_sub_120_p7) c4_B0d_sub_120_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B0d_sub_120_p9 c4_B0d_sub_120_p10) c4_B0d_sub_120_p11)))

private theorem c4_B0d_sub_121_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12508394 12508394) (.lf 13546804 13977182)) (.spT (.lf 12498686 12498686) (.lf 13533607 13963985))) (.lf 18825137 18825137)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12489007 12489007) (.lf 13527009 13957473)) (.spT (.lf 12479355 12479355) (.lf 13513824 13944289))) (.lf 18807652 18807652)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23882417 23882417) (.lf 25960736 26807972)) (.spT (.lf 23866432 23866432) (.lf 25935358 26795284))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12469732 12469732) (.lf 13507213 13934313)) (.spT (.lf 12460136 12460136) (.lf 13500624 13927724))) (.lf 18790295 18790295)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12450568 12450568) (.lf 13494045 13914686)) (.spT (.lf 12441028 12441028) (.lf 13487466 13908107))) (.lf 18773066 18773066)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23850587 23850587) (.lf 25922744 26784844)) (.spT (.lf 23834883 23834883) (.lf 25910074 26759504))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12431516 12431516) (.lf 13474291 13895274)) (.spT (.lf 12422031 12422031) (.lf 13461145 13888701))) (.lf 18755964 18755964)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12412573 12412573) (.lf 13454579 13874432)) (.spT (.lf 12403143 12403143) (.lf 13448012 13867865))) (.lf 18738987 18738987)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23819319 23819319) (.lf 25897441 26746628)) (.spT (.lf 23803892 23803892) (.lf 25884790 26733977))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12393740 12393740) (.lf 13434889 13855073)) (.spT (.lf 12384364 12384364) (.lf 13428329 13848513))) (.lf 18722134 18722134)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12375015 12375015) (.lf 13415222 13835486)) (.spT (.lf 12365693 12365693) (.lf 13408668 13822378))) (.lf 18705405 18705405)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_121_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23788602 23788602) (.lf 25872176 26721104)) (.spT (.lf 23773449 23773449) (.lf 25859543 26695839))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_121 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12508394 12508394) (.lf 13546804 13977182)) (.spT (.lf 12498686 12498686) (.lf 13533607 13963985))) (.lf 18825137 18825137)) (.spT (.spC (.spT (.lf 12489007 12489007) (.lf 13527009 13957473)) (.spT (.lf 12479355 12479355) (.lf 13513824 13944289))) (.lf 18807652 18807652))) (.spC (.spT (.lf 23882417 23882417) (.lf 25960736 26807972)) (.spT (.lf 23866432 23866432) (.lf 25935358 26795284)))) (.spT (.spC (.spT (.spC (.spT (.lf 12469732 12469732) (.lf 13507213 13934313)) (.spT (.lf 12460136 12460136) (.lf 13500624 13927724))) (.lf 18790295 18790295)) (.spT (.spC (.spT (.lf 12450568 12450568) (.lf 13494045 13914686)) (.spT (.lf 12441028 12441028) (.lf 13487466 13908107))) (.lf 18773066 18773066))) (.spC (.spT (.lf 23850587 23850587) (.lf 25922744 26784844)) (.spT (.lf 23834883 23834883) (.lf 25910074 26759504))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12431516 12431516) (.lf 13474291 13895274)) (.spT (.lf 12422031 12422031) (.lf 13461145 13888701))) (.lf 18755964 18755964)) (.spT (.spC (.spT (.lf 12412573 12412573) (.lf 13454579 13874432)) (.spT (.lf 12403143 12403143) (.lf 13448012 13867865))) (.lf 18738987 18738987))) (.spC (.spT (.lf 23819319 23819319) (.lf 25897441 26746628)) (.spT (.lf 23803892 23803892) (.lf 25884790 26733977)))) (.spT (.spC (.spT (.spC (.spT (.lf 12393740 12393740) (.lf 13434889 13855073)) (.spT (.lf 12384364 12384364) (.lf 13428329 13848513))) (.lf 18722134 18722134)) (.spT (.spC (.spT (.lf 12375015 12375015) (.lf 13415222 13835486)) (.spT (.lf 12365693 12365693) (.lf 13408668 13822378))) (.lf 18705405 18705405))) (.spC (.spT (.lf 23788602 23788602) (.lf 25872176 26721104)) (.spT (.lf 23773449 23773449) (.lf 25859543 26695839)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B0d_sub_121_p0 c4_B0d_sub_121_p1) c4_B0d_sub_121_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B0d_sub_121_p3 c4_B0d_sub_121_p4) c4_B0d_sub_121_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B0d_sub_121_p6 c4_B0d_sub_121_p7) c4_B0d_sub_121_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B0d_sub_121_p9 c4_B0d_sub_121_p10) c4_B0d_sub_121_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13009936 13009936) (.lf 14015929 14486253)) (.spT (.lf 12998729 12998729) (.lf 14009078 14472552))) (.lf 19286041 19286041)) (.spT (.spC (.spT (.lf 12987556 12987556) (.lf 13997445 14464635)) (.spT (.lf 12976418 12976418) (.lf 13990617 14450979))) (.lf 19265151 19265151))) (.spC (.spT (.lf 24311412 24311412) (.lf 26343532 27258795)) (.spT (.lf 24291686 24291686) (.lf 26317819 27233082)))) (.spT (.spC (.spT (.spC (.spT (.lf 12965313 12965313) (.lf 13976961 14438517)) (.spT (.lf 12954243 12954243) (.lf 13963325 14431699))) (.lf 19244416 19244416)) (.spT (.spC (.spT (.lf 12943206 12943206) (.lf 13958388 14416895)) (.spT (.lf 12932203 12932203) (.lf 13944797 14410099))) (.lf 19223836 19223836))) (.spC (.spT (.lf 24272131 24272131) (.lf 26292143 27209542)) (.spT (.lf 24252745 24252745) (.lf 26279305 27196704))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12921233 12921233) (.lf 13937948 14402503)) (.spT (.lf 12910297 12910297) (.lf 13924376 14382146))) (.lf 19203408 19203408)) (.spT (.spC (.spT (.lf 12899394 12899394) (.lf 13910765 14375396)) (.spT (.lf 12888524 12888524) (.lf 13903986 14361838))) (.lf 19183132 19183132))) (.spC (.spT (.lf 24233526 24233526) (.lf 26266435 27183474)) (.spT (.lf 24214475 24214475) (.lf 26253622 27157848)))) (.spT (.spC (.spT (.spC (.spT (.lf 12877687 12877687) (.lf 13890434 14348725)) (.spT (.lf 12866882 12866882) (.lf 13883662 14341952))) (.lf 19163007 19163007)) (.spT (.spC (.spT (.lf 12856111 12856111) (.lf 13876797 14328493)) (.spT (.lf 12845372 12845372) (.lf 13863278 14321733))) (.lf 19143030 19143030))) (.spC (.spT (.lf 24195588 24195588) (.lf 26227972 27131847)) (.spT (.lf 24176865 24176865) (.lf 26215184 27106271)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12834665 12834665) (.lf 13848440 14304794)) (.spT (.lf 12823991 12823991) (.lf 13848440 14298039))) (.lf 19123202 19123202)) (.spT (.spC (.spT (.lf 12813348 12813348) (.lf 13828164 14283421)) (.spT (.lf 12802738 12802738) (.lf 13821419 14276676))) (.lf 19103520 19103520))) (.spC (.spT (.lf 24158304 24158304) (.lf 26195884 27101925)) (.spT (.lf 24139905 24139905) (.lf 26183075 27076305)))) (.spT (.spC (.spT (.spC (.spT (.lf 12792160 12792160) (.lf 13807935 14263622)) (.spT (.lf 12781613 12781613) (.lf 13801196 14250144))) (.lf 19083984 19083984)) (.spT (.spC (.spT (.lf 12771098 12771098) (.lf 13794450 14243480)) (.spT (.lf 12760614 12760614) (.lf 13780986 14230016))) (.lf 19064592 19064592))) (.spC (.spT (.lf 24121665 24121665) (.lf 26170340 27063222)) (.spT (.lf 24103585 24103585) (.lf 26157555 27037652))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12750162 12750162) (.lf 13772777 14221051)) (.spT (.lf 12739741 12739741) (.lf 13759340 14207615))) (.lf 19045344 19045344)) (.spT (.spC (.spT (.lf 12729351 12729351) (.lf 13752628 14199744)) (.spT (.lf 12718992 12718992) (.lf 13739198 14193029))) (.lf 19026238 19026238))) (.spC (.spT (.lf 24085661 24085661) (.lf 26132011 27027045)) (.spT (.lf 24067894 24067894) (.lf 26119245 27001513)))) (.spT (.spC (.spT (.spC (.spT (.lf 12708664 12708664) (.lf 13732502 14179994)) (.spT (.lf 12698367 12698367) (.lf 13719092 14173289))) (.lf 19007273 19007273)) (.spT (.spC (.spT (.lf 12688100 12688100) (.lf 13712399 14155157)) (.spT (.lf 12677864 12677864) (.lf 13705701 14148458))) (.lf 18988447 18988447))) (.spC (.spT (.lf 24050281 24050281) (.lf 26106516 26988523)) (.spT (.lf 24032822 24032822) (.lf 26081021 26963028)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12667658 12667658) (.lf 13692767 14133381)) (.spT (.lf 12657482 12657482) (.lf 13686074 14126688))) (.lf 18969761 18969761)) (.spT (.spC (.spT (.lf 12647337 12647337) (.lf 13672719 14113462)) (.spT (.lf 12637221 12637221) (.lf 13666036 14106779))) (.lf 18951212 18951212))) (.spC (.spT (.lf 24015516 24015516) (.lf 26069144 26943420)) (.spT (.lf 23998361 23998361) (.lf 26056422 26930697)))) (.spT (.spC (.spT (.spC (.spT (.lf 12627135 12627135) (.lf 13654553 14092588)) (.spT (.lf 12617079 12617079) (.lf 13647892 14085928))) (.lf 18932800 18932800)) (.spT (.spC (.spT (.lf 12607053 12607053) (.lf 13636263 14081065)) (.spT (.lf 12597056 12597056) (.lf 13622985 14067787))) (.lf 18914523 18914523))) (.spC (.spT (.lf 23981356 23981356) (.lf 26043699 26917710)) (.spT (.lf 23964501 23964501) (.lf 26030994 26905005))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12587089 12587089) (.lf 13622937 14053035)) (.spT (.lf 12577151 12577151) (.lf 13609672 14046402))) (.lf 18896381 18896381)) (.spT (.spC (.spT (.lf 12567242 12567242) (.lf 13602962 14033191)) (.spT (.lf 12557362 12557362) (.lf 13589716 14026568))) (.lf 18878372 18878372))) (.spC (.spT (.lf 23947793 23947793) (.lf 26005530 26879277)) (.spT (.lf 23931231 23931231) (.lf 25992844 26866591)))) (.spT (.spC (.spT (.spC (.spT (.lf 12547511 12547511) (.lf 13586515 14016460)) (.spT (.lf 12537689 12537689) (.lf 13573286 14003231))) (.lf 18860496 18860496)) (.spT (.spC (.spT (.lf 12527895 12527895) (.lf 13560069 13996710)) (.spT (.lf 12518131 12518131) (.lf 13553461 13983493))) (.lf 18842751 18842751))) (.spC (.spT (.lf 23914816 23914816) (.lf 25980140 26843356)) (.spT (.lf 23898545 23898545) (.lf 25967473 26830689)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12508394 12508394) (.lf 13546804 13977182)) (.spT (.lf 12498686 12498686) (.lf 13533607 13963985))) (.lf 18825137 18825137)) (.spT (.spC (.spT (.lf 12489007 12489007) (.lf 13527009 13957473)) (.spT (.lf 12479355 12479355) (.lf 13513824 13944289))) (.lf 18807652 18807652))) (.spC (.spT (.lf 23882417 23882417) (.lf 25960736 26807972)) (.spT (.lf 23866432 23866432) (.lf 25935358 26795284)))) (.spT (.spC (.spT (.spC (.spT (.lf 12469732 12469732) (.lf 13507213 13934313)) (.spT (.lf 12460136 12460136) (.lf 13500624 13927724))) (.lf 18790295 18790295)) (.spT (.spC (.spT (.lf 12450568 12450568) (.lf 13494045 13914686)) (.spT (.lf 12441028 12441028) (.lf 13487466 13908107))) (.lf 18773066 18773066))) (.spC (.spT (.lf 23850587 23850587) (.lf 25922744 26784844)) (.spT (.lf 23834883 23834883) (.lf 25910074 26759504))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12431516 12431516) (.lf 13474291 13895274)) (.spT (.lf 12422031 12422031) (.lf 13461145 13888701))) (.lf 18755964 18755964)) (.spT (.spC (.spT (.lf 12412573 12412573) (.lf 13454579 13874432)) (.spT (.lf 12403143 12403143) (.lf 13448012 13867865))) (.lf 18738987 18738987))) (.spC (.spT (.lf 23819319 23819319) (.lf 25897441 26746628)) (.spT (.lf 23803892 23803892) (.lf 25884790 26733977)))) (.spT (.spC (.spT (.spC (.spT (.lf 12393740 12393740) (.lf 13434889 13855073)) (.spT (.lf 12384364 12384364) (.lf 13428329 13848513))) (.lf 18722134 18722134)) (.spT (.spC (.spT (.lf 12375015 12375015) (.lf 13415222 13835486)) (.spT (.lf 12365693 12365693) (.lf 13408668 13822378))) (.lf 18705405 18705405))) (.spC (.spT (.lf 23788602 23788602) (.lf 25872176 26721104)) (.spT (.lf 23773449 23773449) (.lf 25859543 26695839)))))) = true) :=
  ⟨c4_B0d_sub_118, c4_B0d_sub_119, c4_B0d_sub_120, c4_B0d_sub_121⟩
