-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:38.51197+00:00
-- url     : https://prove2.me/submissions/09ccf32d-e6d8-4c5b-a85c-9e6c6fdc4272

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

private theorem c4_B4_sub_33_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 180516517 245855938) (.lf 213451401 292548432)) (.spT (.lf 182465174 246820652) (.lf 215755587 293595789))) (.spC (.spT (.lf 184189824 247747986) (.lf 218299051 295500903)) (.spT (.lf 186180087 249164038) (.lf 220657881 297001977)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_33_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 188020281 250426988) (.lf 222838851 298737755)) (.spT (.lf 189796267 251608699) (.lf 225465636 300488944))) (.spC (.spT (.lf 191654199 253115175) (.lf 227672738 302473913)) (.spT (.lf 193273613 254369773) (.lf 230130442 304261334)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_33 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 180516517 245855938) (.lf 213451401 292548432)) (.spT (.lf 182465174 246820652) (.lf 215755587 293595789))) (.spC (.spT (.lf 184189824 247747986) (.lf 218299051 295500903)) (.spT (.lf 186180087 249164038) (.lf 220657881 297001977)))) (.spC (.spC (.spT (.lf 188020281 250426988) (.lf 222838851 298737755)) (.spT (.lf 189796267 251608699) (.lf 225465636 300488944))) (.spC (.spT (.lf 191654199 253115175) (.lf 227672738 302473913)) (.spT (.lf 193273613 254369773) (.lf 230130442 304261334))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B4_sub_33_p0 c4_B4_sub_33_p1)

private theorem c4_B4_sub_34_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 345777088 483630096) (.lf 345777088 483630096)) (.lf 409809882 581280107)) (.spT (.spC (.lf 354695941 490470107) (.lf 354695941 490470107)) (.lf 420380375 589817813))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_34_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 362843733 496885393) (.lf 432037189 598144109)) (.spT (.lf 372440343 504934162) (.lf 441410777 606665552))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_34 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 345777088 483630096) (.lf 345777088 483630096)) (.lf 409809882 581280107)) (.spT (.spC (.lf 354695941 490470107) (.lf 354695941 490470107)) (.lf 420380375 589817813))) (.spC (.spT (.lf 362843733 496885393) (.lf 432037189 598144109)) (.spT (.lf 372440343 504934162) (.lf 441410777 606665552)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B4_sub_34_p0 c4_B4_sub_34_p1)

theorem c4_B4_sub_35 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 668915916 989454760) (.lf 668915916 989454760)) (.lf 789135827 1195986402)) (.spT (.spC (.lf 700595738 1018361514) (.lf 700595738 1018361514)) (.lf 830335690 1232432434))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_36 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1133605595 1844385429) (.lf 1242839539 2067708159)) (.lf 1280349787 2097716357)) (.spC (.lf 1693553582 3023060067) (.lf 1693553582 3023060067))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_38_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 18327501 18327501) (.lf 18310072 23343356)) (.spT (.lf 18278270 18278270) (.lf 18283276 23298697))) (.spT (.lf 18205125 18205125) (.lf 18220614 23218102))) (.lf 22999849 29327437)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18108890 18108890) (.lf 18148112 23087638)) (.spT (.lf 18014100 18014100) (.lf 18060014 22999540))) (.lf 22865609 29126076)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17920721 17920721) (.lf 17998190 22888365)) (.spT (.lf 17828724 17828724) (.lf 17910650 22792071))) (.lf 22720834 28914832)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17738078 17738078) (.lf 17849606 22689129)) (.spT (.lf 17648753 17648753) (.lf 17779949 22584644))) (.lf 22599214 28726874)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17560721 17560721) (.lf 17711126 22494798)) (.spT (.lf 17473954 17473954) (.lf 17641874 22390921))) (.lf 22467724 28551752)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17388426 17388426) (.lf 17563428 22289599)) (.spT (.lf 17304109 17304109) (.lf 17494888 22203923))) (.lf 22347517 28365978)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17220979 17220979) (.lf 17443557 22111397)) (.spT (.lf 17139011 17139011) (.lf 17383907 22017660))) (.lf 22227523 28180714)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17058181 17058181) (.lf 17314460 21928312)) (.spT (.lf 16978466 16978466) (.lf 17246958 21827058))) (.lf 22119307 28029212)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p8 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16899842 16899842) (.lf 17187098 21748648)) (.spT (.lf 16822287 16822287) (.lf 17120157 21664972))) (.lf 21990197 27856971)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p9 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16745781 16745781) (.lf 17060474 21580741)) (.spT (.lf 16670303 16670303) (.lf 17002333 21489375))) (.lf 21883033 27685508)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p10 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16595831 16595831) (.lf 16944158 21405470)) (.spT (.lf 14452731 18221007) (.lf 16894517 21322735))) (.lf 21797509 27536019)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p11 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14394188 18162001) (.lf 16826083 21251165)) (.spT (.lf 14286606 18089106) (.lf 16776932 21169246))) (.lf 26605842 33572883)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p12 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14296275 18013183) (.lf 16711628 21081334)) (.spT (.lf 14189344 17891858) (.lf 16662716 21016117))) (.lf 26476423 33479146)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p13 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14155592 17845798) (.lf 16623080 20930159)) (.spT (.lf 14100831 17761083) (.lf 16558774 20865853))) (.lf 26373301 33328734)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p14 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14051450 17687754) (.lf 16500785 20781651)) (.spT (.lf 14010163 17600066) (.lf 16452301 20717006))) (.lf 26244801 33151812)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_38_p15 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13950280 17525634) (.lf 16381980 20629251)) (.spT (.lf 13859272 17435995) (.lf 16350109 20565508))) (.lf 26308995 33085826)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_38 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 18327501 18327501) (.lf 18310072 23343356)) (.spT (.lf 18278270 18278270) (.lf 18283276 23298697))) (.spT (.lf 18205125 18205125) (.lf 18220614 23218102))) (.lf 22999849 29327437)) (.spT (.spC (.spT (.lf 18108890 18108890) (.lf 18148112 23087638)) (.spT (.lf 18014100 18014100) (.lf 18060014 22999540))) (.lf 22865609 29126076))) (.spC (.spT (.spC (.spT (.lf 17920721 17920721) (.lf 17998190 22888365)) (.spT (.lf 17828724 17828724) (.lf 17910650 22792071))) (.lf 22720834 28914832)) (.spT (.spC (.spT (.lf 17738078 17738078) (.lf 17849606 22689129)) (.spT (.lf 17648753 17648753) (.lf 17779949 22584644))) (.lf 22599214 28726874)))) (.spC (.spC (.spT (.spC (.spT (.lf 17560721 17560721) (.lf 17711126 22494798)) (.spT (.lf 17473954 17473954) (.lf 17641874 22390921))) (.lf 22467724 28551752)) (.spT (.spC (.spT (.lf 17388426 17388426) (.lf 17563428 22289599)) (.spT (.lf 17304109 17304109) (.lf 17494888 22203923))) (.lf 22347517 28365978))) (.spC (.spT (.spC (.spT (.lf 17220979 17220979) (.lf 17443557 22111397)) (.spT (.lf 17139011 17139011) (.lf 17383907 22017660))) (.lf 22227523 28180714)) (.spT (.spC (.spT (.lf 17058181 17058181) (.lf 17314460 21928312)) (.spT (.lf 16978466 16978466) (.lf 17246958 21827058))) (.lf 22119307 28029212))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16899842 16899842) (.lf 17187098 21748648)) (.spT (.lf 16822287 16822287) (.lf 17120157 21664972))) (.lf 21990197 27856971)) (.spT (.spC (.spT (.lf 16745781 16745781) (.lf 17060474 21580741)) (.spT (.lf 16670303 16670303) (.lf 17002333 21489375))) (.lf 21883033 27685508))) (.spC (.spT (.spC (.spT (.lf 16595831 16595831) (.lf 16944158 21405470)) (.spT (.lf 14452731 18221007) (.lf 16894517 21322735))) (.lf 21797509 27536019)) (.spT (.spC (.spT (.lf 14394188 18162001) (.lf 16826083 21251165)) (.spT (.lf 14286606 18089106) (.lf 16776932 21169246))) (.lf 26605842 33572883)))) (.spC (.spC (.spT (.spC (.spT (.lf 14296275 18013183) (.lf 16711628 21081334)) (.spT (.lf 14189344 17891858) (.lf 16662716 21016117))) (.lf 26476423 33479146)) (.spT (.spC (.spT (.lf 14155592 17845798) (.lf 16623080 20930159)) (.spT (.lf 14100831 17761083) (.lf 16558774 20865853))) (.lf 26373301 33328734))) (.spC (.spT (.spC (.spT (.lf 14051450 17687754) (.lf 16500785 20781651)) (.spT (.lf 14010163 17600066) (.lf 16452301 20717006))) (.lf 26244801 33151812)) (.spT (.spC (.spT (.lf 13950280 17525634) (.lf 16381980 20629251)) (.spT (.lf 13859272 17435995) (.lf 16350109 20565508))) (.lf 26308995 33085826)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p0 c4_B4_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p2 c4_B4_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p4 c4_B4_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p6 c4_B4_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p8 c4_B4_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p10 c4_B4_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p12 c4_B4_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B4_sub_38_p14 c4_B4_sub_38_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 180516517 245855938) (.lf 213451401 292548432)) (.spT (.lf 182465174 246820652) (.lf 215755587 293595789))) (.spC (.spT (.lf 184189824 247747986) (.lf 218299051 295500903)) (.spT (.lf 186180087 249164038) (.lf 220657881 297001977)))) (.spC (.spC (.spT (.lf 188020281 250426988) (.lf 222838851 298737755)) (.spT (.lf 189796267 251608699) (.lf 225465636 300488944))) (.spC (.spT (.lf 191654199 253115175) (.lf 227672738 302473913)) (.spT (.lf 193273613 254369773) (.lf 230130442 304261334))))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 345777088 483630096) (.lf 345777088 483630096)) (.lf 409809882 581280107)) (.spT (.spC (.lf 354695941 490470107) (.lf 354695941 490470107)) (.lf 420380375 589817813))) (.spC (.spT (.lf 362843733 496885393) (.lf 432037189 598144109)) (.spT (.lf 372440343 504934162) (.lf 441410777 606665552)))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 668915916 989454760) (.lf 668915916 989454760)) (.lf 789135827 1195986402)) (.spT (.spC (.lf 700595738 1018361514) (.lf 700595738 1018361514)) (.lf 830335690 1232432434))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1133605595 1844385429) (.lf 1242839539 2067708159)) (.lf 1280349787 2097716357)) (.spC (.lf 1693553582 3023060067) (.lf 1693553582 3023060067))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 18327501 18327501) (.lf 18310072 23343356)) (.spT (.lf 18278270 18278270) (.lf 18283276 23298697))) (.spT (.lf 18205125 18205125) (.lf 18220614 23218102))) (.lf 22999849 29327437)) (.spT (.spC (.spT (.lf 18108890 18108890) (.lf 18148112 23087638)) (.spT (.lf 18014100 18014100) (.lf 18060014 22999540))) (.lf 22865609 29126076))) (.spC (.spT (.spC (.spT (.lf 17920721 17920721) (.lf 17998190 22888365)) (.spT (.lf 17828724 17828724) (.lf 17910650 22792071))) (.lf 22720834 28914832)) (.spT (.spC (.spT (.lf 17738078 17738078) (.lf 17849606 22689129)) (.spT (.lf 17648753 17648753) (.lf 17779949 22584644))) (.lf 22599214 28726874)))) (.spC (.spC (.spT (.spC (.spT (.lf 17560721 17560721) (.lf 17711126 22494798)) (.spT (.lf 17473954 17473954) (.lf 17641874 22390921))) (.lf 22467724 28551752)) (.spT (.spC (.spT (.lf 17388426 17388426) (.lf 17563428 22289599)) (.spT (.lf 17304109 17304109) (.lf 17494888 22203923))) (.lf 22347517 28365978))) (.spC (.spT (.spC (.spT (.lf 17220979 17220979) (.lf 17443557 22111397)) (.spT (.lf 17139011 17139011) (.lf 17383907 22017660))) (.lf 22227523 28180714)) (.spT (.spC (.spT (.lf 17058181 17058181) (.lf 17314460 21928312)) (.spT (.lf 16978466 16978466) (.lf 17246958 21827058))) (.lf 22119307 28029212))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16899842 16899842) (.lf 17187098 21748648)) (.spT (.lf 16822287 16822287) (.lf 17120157 21664972))) (.lf 21990197 27856971)) (.spT (.spC (.spT (.lf 16745781 16745781) (.lf 17060474 21580741)) (.spT (.lf 16670303 16670303) (.lf 17002333 21489375))) (.lf 21883033 27685508))) (.spC (.spT (.spC (.spT (.lf 16595831 16595831) (.lf 16944158 21405470)) (.spT (.lf 14452731 18221007) (.lf 16894517 21322735))) (.lf 21797509 27536019)) (.spT (.spC (.spT (.lf 14394188 18162001) (.lf 16826083 21251165)) (.spT (.lf 14286606 18089106) (.lf 16776932 21169246))) (.lf 26605842 33572883)))) (.spC (.spC (.spT (.spC (.spT (.lf 14296275 18013183) (.lf 16711628 21081334)) (.spT (.lf 14189344 17891858) (.lf 16662716 21016117))) (.lf 26476423 33479146)) (.spT (.spC (.spT (.lf 14155592 17845798) (.lf 16623080 20930159)) (.spT (.lf 14100831 17761083) (.lf 16558774 20865853))) (.lf 26373301 33328734))) (.spC (.spT (.spC (.spT (.lf 14051450 17687754) (.lf 16500785 20781651)) (.spT (.lf 14010163 17600066) (.lf 16452301 20717006))) (.lf 26244801 33151812)) (.spT (.spC (.spT (.lf 13950280 17525634) (.lf 16381980 20629251)) (.spT (.lf 13859272 17435995) (.lf 16350109 20565508))) (.lf 26308995 33085826)))))) = true) :=
  ⟨c4_B4_sub_33, c4_B4_sub_34, c4_B4_sub_35, c4_B4_sub_36, c4_B4_bot_s0_4, c4_B4_sub_38⟩
