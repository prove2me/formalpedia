-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P03_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:17.482263+00:00
-- url     : https://prove2.me/submissions/09cfe422-ac32-4b31-939c-3ce6e509939c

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_88_p0 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16203451 18402551) (.lf 19027905 21524317)) (.spT (.lf 16187596 18377678) (.lf 19009287 21496390))) (.lf 30234619 34243721)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p1 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16187596 18360188) (.lf 19009287 21478900)) (.spT (.lf 16187596 18341570) (.lf 19009287 21460281))) (.lf 30234619 34207613)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p2 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171741 18169461) (.lf 18990669 21433482)) (.spT (.lf 16155887 18144734) (.lf 18972051 21405555))) (.lf 30234619 34171504)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p3 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16155887 18127244) (.lf 18972051 21388065)) (.spT (.lf 16140032 18093207) (.lf 18953432 21350828))) (.lf 30234619 34135396)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p4 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16140028 18075714) (.lf 18953428 21333334)) (.spT (.lf 16140028 18057095) (.lf 18953428 21314716))) (.lf 30234612 34099281)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p5 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16121611 18033461) (.lf 18931800 21287364)) (.spT (.lf 16121611 18024199) (.lf 18931800 21278102))) (.lf 30330901 34171509)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p6 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16118252 17997929) (.lf 18927856 21251154)) (.spT (.lf 16110405 17981083) (.lf 18918640 21232724))) (.lf 30330908 34135396)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p7 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16102557 17964989) (.lf 18909425 21215046)) (.spT (.lf 16020881 17938927) (.lf 18900210 21187401))) (.lf 30427196 34099288)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p8 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16013055 17925687) (.lf 18890977 21172574)) (.spT (.lf 16005244 17899625) (.lf 18881762 21144928))) (.lf 30427167 34075233)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p9 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16005244 17881609) (.lf 18881762 21126912)) (.spT (.lf 15997428 17864755) (.lf 18872542 21108473))) (.lf 30442024 34054311)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p10 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15989621 17848619) (.lf 18863332 21090754)) (.spT (.lf 15989621 17830179) (.lf 18863332 21072315))) (.lf 30442039 34018159)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p11 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15981795 17813724) (.lf 18854099 21054272)) (.spT (.lf 15908146 17786051) (.lf 18854099 21026599))) (.lf 30456910 33997216)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p12 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15904387 17776868) (.lf 18849643 21016651)) (.spT (.lf 15888900 17761669) (.lf 18831289 20998297))) (.lf 30553242 34069604)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p13 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15888915 17734375) (.lf 18831307 20971005)) (.spT (.lf 15881169 17717590) (.lf 18822126 20952642))) (.lf 30568168 34048698)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p14 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15884555 17707764) (.lf 18826139 20943507)) (.spT (.lf 15869133 17619159) (.lf 18807861 20925229))) (.lf 30583101 34027777)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_88_p15 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15884555 17665367) (.lf 18826139 20901110)) (.spT (.lf 15869133 17576762) (.lf 18807861 20882832))) (.lf 30679578 34003658)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_88 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16203451 18402551) (.lf 19027905 21524317)) (.spT (.lf 16187596 18377678) (.lf 19009287 21496390))) (.lf 30234619 34243721)) (.spT (.spC (.spT (.lf 16187596 18360188) (.lf 19009287 21478900)) (.spT (.lf 16187596 18341570) (.lf 19009287 21460281))) (.lf 30234619 34207613))) (.spC (.spT (.spC (.spT (.lf 16171741 18169461) (.lf 18990669 21433482)) (.spT (.lf 16155887 18144734) (.lf 18972051 21405555))) (.lf 30234619 34171504)) (.spT (.spC (.spT (.lf 16155887 18127244) (.lf 18972051 21388065)) (.spT (.lf 16140032 18093207) (.lf 18953432 21350828))) (.lf 30234619 34135396)))) (.spC (.spC (.spT (.spC (.spT (.lf 16140028 18075714) (.lf 18953428 21333334)) (.spT (.lf 16140028 18057095) (.lf 18953428 21314716))) (.lf 30234612 34099281)) (.spT (.spC (.spT (.lf 16121611 18033461) (.lf 18931800 21287364)) (.spT (.lf 16121611 18024199) (.lf 18931800 21278102))) (.lf 30330901 34171509))) (.spC (.spT (.spC (.spT (.lf 16118252 17997929) (.lf 18927856 21251154)) (.spT (.lf 16110405 17981083) (.lf 18918640 21232724))) (.lf 30330908 34135396)) (.spT (.spC (.spT (.lf 16102557 17964989) (.lf 18909425 21215046)) (.spT (.lf 16020881 17938927) (.lf 18900210 21187401))) (.lf 30427196 34099288))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16013055 17925687) (.lf 18890977 21172574)) (.spT (.lf 16005244 17899625) (.lf 18881762 21144928))) (.lf 30427167 34075233)) (.spT (.spC (.spT (.lf 16005244 17881609) (.lf 18881762 21126912)) (.spT (.lf 15997428 17864755) (.lf 18872542 21108473))) (.lf 30442024 34054311))) (.spC (.spT (.spC (.spT (.lf 15989621 17848619) (.lf 18863332 21090754)) (.spT (.lf 15989621 17830179) (.lf 18863332 21072315))) (.lf 30442039 34018159)) (.spT (.spC (.spT (.lf 15981795 17813724) (.lf 18854099 21054272)) (.spT (.lf 15908146 17786051) (.lf 18854099 21026599))) (.lf 30456910 33997216)))) (.spC (.spC (.spT (.spC (.spT (.lf 15904387 17776868) (.lf 18849643 21016651)) (.spT (.lf 15888900 17761669) (.lf 18831289 20998297))) (.lf 30553242 34069604)) (.spT (.spC (.spT (.lf 15888915 17734375) (.lf 18831307 20971005)) (.spT (.lf 15881169 17717590) (.lf 18822126 20952642))) (.lf 30568168 34048698))) (.spC (.spT (.spC (.spT (.lf 15884555 17707764) (.lf 18826139 20943507)) (.spT (.lf 15869133 17619159) (.lf 18807861 20925229))) (.lf 30583101 34027777)) (.spT (.spC (.spT (.lf 15884555 17665367) (.lf 18826139 20901110)) (.spT (.lf 15869133 17576762) (.lf 18807861 20882832))) (.lf 30679578 34003658)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p0 c4_B5_sub_88_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p2 c4_B5_sub_88_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p4 c4_B5_sub_88_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p6 c4_B5_sub_88_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p8 c4_B5_sub_88_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p10 c4_B5_sub_88_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p12 c4_B5_sub_88_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B5_sub_88_p14 c4_B5_sub_88_p15))))

private theorem c4_B5_sub_89_p0 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46149110 46149110) (.lf 46266566 53494493)) (.spT (.lf 46149676 46149676) (.lf 46311771 53471891))) (.spC (.spT (.lf 46151952 46151952) (.lf 46357019 53449266)) (.spT (.lf 46155912 46155912) (.lf 46402312 53426620)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p1 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46161528 46161528) (.lf 46447671 53403907)) (.spT (.lf 46168776 46168776) (.lf 46493052 53403907))) (.spC (.spT (.lf 46177631 46177631) (.lf 46538489 53381183)) (.spT (.lf 46188069 46188069) (.lf 46606727 53381183)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p2 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46200068 46200068) (.lf 46651955 53380983)) (.spT (.lf 46213604 46213604) (.lf 46697535 53358192))) (.spC (.spT (.lf 46228658 46228658) (.lf 46765962 53358192)) (.spT (.lf 46245207 46245207) (.lf 46811655 53358192)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p3 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46263233 46263233) (.lf 46880339 53358192)) (.spT (.lf 46282715 46282715) (.lf 46949044 53358192))) (.spC (.spT (.lf 46303635 46303635) (.lf 46994916 53358192)) (.spT (.lf 46325976 46325976) (.lf 47063823 53358192)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p4 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46349718 46349718) (.lf 47131551 53380581)) (.spT (.lf 46374847 46374847) (.lf 47200625 53380581))) (.spC (.spT (.lf 46401345 46401345) (.lf 47246742 53380547)) (.spT (.lf 46429197 46429197) (.lf 47339111 53403639)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p5 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46458387 46458387) (.lf 47385341 53403504)) (.spT (.lf 46488901 46488901) (.lf 47454787 53426653))) (.spC (.spT (.lf 46520725 46520725) (.lf 47524392 53426664)) (.spT (.lf 46553845 46553845) (.lf 47617304 53449892)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p6 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46588247 46588247) (.lf 47687129 53473087)) (.spT (.lf 46623920 46623920) (.lf 47757017 53496383))) (.spC (.spT (.lf 46660851 46660851) (.lf 47826986 53519747)) (.spT (.lf 46699028 46699028) (.lf 47920489 53543123)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_89_p7 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46738440 46738440) (.lf 47990594 53566522)) (.spT (.lf 46779076 46779076) (.lf 48060928 53589966))) (.spC (.spT (.lf 46820925 46820925) (.lf 48154946 53613502)) (.spT (.lf 46863976 46863976) (.lf 48225520 53637027)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_89 :
    evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46149110 46149110) (.lf 46266566 53494493)) (.spT (.lf 46149676 46149676) (.lf 46311771 53471891))) (.spC (.spT (.lf 46151952 46151952) (.lf 46357019 53449266)) (.spT (.lf 46155912 46155912) (.lf 46402312 53426620)))) (.spC (.spC (.spT (.lf 46161528 46161528) (.lf 46447671 53403907)) (.spT (.lf 46168776 46168776) (.lf 46493052 53403907))) (.spC (.spT (.lf 46177631 46177631) (.lf 46538489 53381183)) (.spT (.lf 46188069 46188069) (.lf 46606727 53381183))))) (.spC (.spC (.spC (.spT (.lf 46200068 46200068) (.lf 46651955 53380983)) (.spT (.lf 46213604 46213604) (.lf 46697535 53358192))) (.spC (.spT (.lf 46228658 46228658) (.lf 46765962 53358192)) (.spT (.lf 46245207 46245207) (.lf 46811655 53358192)))) (.spC (.spC (.spT (.lf 46263233 46263233) (.lf 46880339 53358192)) (.spT (.lf 46282715 46282715) (.lf 46949044 53358192))) (.spC (.spT (.lf 46303635 46303635) (.lf 46994916 53358192)) (.spT (.lf 46325976 46325976) (.lf 47063823 53358192)))))) (.spC (.spC (.spC (.spC (.spT (.lf 46349718 46349718) (.lf 47131551 53380581)) (.spT (.lf 46374847 46374847) (.lf 47200625 53380581))) (.spC (.spT (.lf 46401345 46401345) (.lf 47246742 53380547)) (.spT (.lf 46429197 46429197) (.lf 47339111 53403639)))) (.spC (.spC (.spT (.lf 46458387 46458387) (.lf 47385341 53403504)) (.spT (.lf 46488901 46488901) (.lf 47454787 53426653))) (.spC (.spT (.lf 46520725 46520725) (.lf 47524392 53426664)) (.spT (.lf 46553845 46553845) (.lf 47617304 53449892))))) (.spC (.spC (.spC (.spT (.lf 46588247 46588247) (.lf 47687129 53473087)) (.spT (.lf 46623920 46623920) (.lf 47757017 53496383))) (.spC (.spT (.lf 46660851 46660851) (.lf 47826986 53519747)) (.spT (.lf 46699028 46699028) (.lf 47920489 53543123)))) (.spC (.spC (.spT (.lf 46738440 46738440) (.lf 47990594 53566522)) (.spT (.lf 46779076 46779076) (.lf 48060928 53589966))) (.spC (.spT (.lf 46820925 46820925) (.lf 48154946 53613502)) (.spT (.lf 46863976 46863976) (.lf 48225520 53637027))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B5_sub_89_p0 c4_B5_sub_89_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B5_sub_89_p2 c4_B5_sub_89_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B5_sub_89_p4 c4_B5_sub_89_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B5_sub_89_p6 c4_B5_sub_89_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16203451 18402551) (.lf 19027905 21524317)) (.spT (.lf 16187596 18377678) (.lf 19009287 21496390))) (.lf 30234619 34243721)) (.spT (.spC (.spT (.lf 16187596 18360188) (.lf 19009287 21478900)) (.spT (.lf 16187596 18341570) (.lf 19009287 21460281))) (.lf 30234619 34207613))) (.spC (.spT (.spC (.spT (.lf 16171741 18169461) (.lf 18990669 21433482)) (.spT (.lf 16155887 18144734) (.lf 18972051 21405555))) (.lf 30234619 34171504)) (.spT (.spC (.spT (.lf 16155887 18127244) (.lf 18972051 21388065)) (.spT (.lf 16140032 18093207) (.lf 18953432 21350828))) (.lf 30234619 34135396)))) (.spC (.spC (.spT (.spC (.spT (.lf 16140028 18075714) (.lf 18953428 21333334)) (.spT (.lf 16140028 18057095) (.lf 18953428 21314716))) (.lf 30234612 34099281)) (.spT (.spC (.spT (.lf 16121611 18033461) (.lf 18931800 21287364)) (.spT (.lf 16121611 18024199) (.lf 18931800 21278102))) (.lf 30330901 34171509))) (.spC (.spT (.spC (.spT (.lf 16118252 17997929) (.lf 18927856 21251154)) (.spT (.lf 16110405 17981083) (.lf 18918640 21232724))) (.lf 30330908 34135396)) (.spT (.spC (.spT (.lf 16102557 17964989) (.lf 18909425 21215046)) (.spT (.lf 16020881 17938927) (.lf 18900210 21187401))) (.lf 30427196 34099288))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16013055 17925687) (.lf 18890977 21172574)) (.spT (.lf 16005244 17899625) (.lf 18881762 21144928))) (.lf 30427167 34075233)) (.spT (.spC (.spT (.lf 16005244 17881609) (.lf 18881762 21126912)) (.spT (.lf 15997428 17864755) (.lf 18872542 21108473))) (.lf 30442024 34054311))) (.spC (.spT (.spC (.spT (.lf 15989621 17848619) (.lf 18863332 21090754)) (.spT (.lf 15989621 17830179) (.lf 18863332 21072315))) (.lf 30442039 34018159)) (.spT (.spC (.spT (.lf 15981795 17813724) (.lf 18854099 21054272)) (.spT (.lf 15908146 17786051) (.lf 18854099 21026599))) (.lf 30456910 33997216)))) (.spC (.spC (.spT (.spC (.spT (.lf 15904387 17776868) (.lf 18849643 21016651)) (.spT (.lf 15888900 17761669) (.lf 18831289 20998297))) (.lf 30553242 34069604)) (.spT (.spC (.spT (.lf 15888915 17734375) (.lf 18831307 20971005)) (.spT (.lf 15881169 17717590) (.lf 18822126 20952642))) (.lf 30568168 34048698))) (.spC (.spT (.spC (.spT (.lf 15884555 17707764) (.lf 18826139 20943507)) (.spT (.lf 15869133 17619159) (.lf 18807861 20925229))) (.lf 30583101 34027777)) (.spT (.spC (.spT (.lf 15884555 17665367) (.lf 18826139 20901110)) (.spT (.lf 15869133 17576762) (.lf 18807861 20882832))) (.lf 30679578 34003658)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 46149110 46149110) (.lf 46266566 53494493)) (.spT (.lf 46149676 46149676) (.lf 46311771 53471891))) (.spC (.spT (.lf 46151952 46151952) (.lf 46357019 53449266)) (.spT (.lf 46155912 46155912) (.lf 46402312 53426620)))) (.spC (.spC (.spT (.lf 46161528 46161528) (.lf 46447671 53403907)) (.spT (.lf 46168776 46168776) (.lf 46493052 53403907))) (.spC (.spT (.lf 46177631 46177631) (.lf 46538489 53381183)) (.spT (.lf 46188069 46188069) (.lf 46606727 53381183))))) (.spC (.spC (.spC (.spT (.lf 46200068 46200068) (.lf 46651955 53380983)) (.spT (.lf 46213604 46213604) (.lf 46697535 53358192))) (.spC (.spT (.lf 46228658 46228658) (.lf 46765962 53358192)) (.spT (.lf 46245207 46245207) (.lf 46811655 53358192)))) (.spC (.spC (.spT (.lf 46263233 46263233) (.lf 46880339 53358192)) (.spT (.lf 46282715 46282715) (.lf 46949044 53358192))) (.spC (.spT (.lf 46303635 46303635) (.lf 46994916 53358192)) (.spT (.lf 46325976 46325976) (.lf 47063823 53358192)))))) (.spC (.spC (.spC (.spC (.spT (.lf 46349718 46349718) (.lf 47131551 53380581)) (.spT (.lf 46374847 46374847) (.lf 47200625 53380581))) (.spC (.spT (.lf 46401345 46401345) (.lf 47246742 53380547)) (.spT (.lf 46429197 46429197) (.lf 47339111 53403639)))) (.spC (.spC (.spT (.lf 46458387 46458387) (.lf 47385341 53403504)) (.spT (.lf 46488901 46488901) (.lf 47454787 53426653))) (.spC (.spT (.lf 46520725 46520725) (.lf 47524392 53426664)) (.spT (.lf 46553845 46553845) (.lf 47617304 53449892))))) (.spC (.spC (.spC (.spT (.lf 46588247 46588247) (.lf 47687129 53473087)) (.spT (.lf 46623920 46623920) (.lf 47757017 53496383))) (.spC (.spT (.lf 46660851 46660851) (.lf 47826986 53519747)) (.spT (.lf 46699028 46699028) (.lf 47920489 53543123)))) (.spC (.spC (.spT (.lf 46738440 46738440) (.lf 47990594 53566522)) (.spT (.lf 46779076 46779076) (.lf 48060928 53589966))) (.spC (.spT (.lf 46820925 46820925) (.lf 48154946 53613502)) (.spT (.lf 46863976 46863976) (.lf 48225520 53637027))))))) = true) :=
  ⟨c4_B5_sub_88, c4_B5_sub_89⟩
