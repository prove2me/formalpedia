-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:28.010114+00:00
-- url     : https://prove2.me/submissions/ec2e2b6f-5fe8-405c-bca8-36e1fc8a0d02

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

private theorem c4_B8_sub_4_p0 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10199234 20960538) (.lf 13321448 27309040)) (.spT (.lf 10159510 20738912) (.lf 13269563 27166357))) (.spC (.spT (.lf 10109854 20627593) (.lf 13204707 27023623)) (.spT (.lf 10019060 20498088) (.lf 13153227 26869182)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p1 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9980374 20331367) (.lf 13102440 26729043)) (.spT (.lf 9890482 20164853) (.lf 13051358 26588568))) (.spC (.spT (.lf 9842470 20069373) (.lf 12988002 26461906)) (.spT (.lf 9799260 19958055) (.lf 12930982 26322522)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p2 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9756252 19809780) (.lf 12874230 26196605)) (.spT (.lf 9718216 19709200) (.lf 12824038 26071125))) (.spC (.spT (.lf 9630429 19559113) (.lf 12774041 25946133)) (.spT (.lf 9602270 19453285) (.lf 12736690 25821630)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p3 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9515419 19317210) (.lf 12687226 25710382)) (.spT (.lf 9478322 19181477) (.lf 12637763 25599091))) (.spC (.spT (.lf 9450562 19089162) (.lf 12600750 25487980)) (.spT (.lf 9413718 18991294) (.lf 12551624 25365166)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p4 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9377640 18896352) (.lf 12503519 25245795)) (.spT (.lf 9350193 18811248) (.lf 12466924 25142108))) (.spC (.spT (.lf 9221261 18632545) (.lf 12424436 25038895)) (.spT (.lf 9189790 18545370) (.lf 12382032 24929855)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p5 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 9162961 18467646) (.lf 12345885 24833493)) (.spT (.spC (.lf 9232339 18389996) (.lf 9124148 18326884)) (.lf 12309785 24737229))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p6 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 9106537 18270837) (.spT (.lf 7519040 15033888) (.lf 9079595 18225933))) (.lf 12261794 24629248)) (.spT (.spC (.lf 8978400 18044515) (.lf 8978400 18044515)) (.lf 12225906 24539527))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p7 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 8952548 17963641) (.spT (.lf 7386917 14797410) (.lf 9005004 18033583))) (.lf 12190703 24439952)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p8 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7365297 14765353) (.lf 8978648 17992055)) (.spT (.lf 7350996 14719316) (.lf 8961214 17939752))) (.lf 12155023 24344805)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p9 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7336615 14681490) (.lf 8943684 17895626)) (.spT (.lf 7322356 14635587) (.lf 8926300 17843477))) (.lf 12119456 24255863)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p10 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7300935 14601093) (.lf 8900187 17799598)) (.spT (.lf 7286717 14563991) (.lf 8882855 17756267))) (.lf 12084002 24167227)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p11 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7272510 14523704) (.lf 8865536 17709756)) (.spT (.lf 7258334 14486710) (.lf 8848255 17666552))) (.lf 12048687 24084699)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p12 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7240644 14449434) (.lf 8826690 17621526)) (.spT (.lf 7230043 14380880) (.lf 8813767 17582756))) (.lf 12013457 23990752)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p13 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7212399 14342547) (.lf 8792257 17536609)) (.spT (.lf 7201828 14338570) (.lf 8779372 17493657))) (.lf 11978284 23908663)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_4_p14 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7146549 14235855) (.lf 8753668 17450092)) (.spT (.lf 7166677 14199283) (.lf 8736520 17407224))) (.lf 11954912 23826860)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_4 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 10199234 20960538) (.lf 13321448 27309040)) (.spT (.lf 10159510 20738912) (.lf 13269563 27166357))) (.spC (.spT (.lf 10109854 20627593) (.lf 13204707 27023623)) (.spT (.lf 10019060 20498088) (.lf 13153227 26869182)))) (.spC (.spC (.spT (.lf 9980374 20331367) (.lf 13102440 26729043)) (.spT (.lf 9890482 20164853) (.lf 13051358 26588568))) (.spC (.spT (.lf 9842470 20069373) (.lf 12988002 26461906)) (.spT (.lf 9799260 19958055) (.lf 12930982 26322522))))) (.spC (.spC (.spC (.spT (.lf 9756252 19809780) (.lf 12874230 26196605)) (.spT (.lf 9718216 19709200) (.lf 12824038 26071125))) (.spC (.spT (.lf 9630429 19559113) (.lf 12774041 25946133)) (.spT (.lf 9602270 19453285) (.lf 12736690 25821630)))) (.spC (.spC (.spT (.lf 9515419 19317210) (.lf 12687226 25710382)) (.spT (.lf 9478322 19181477) (.lf 12637763 25599091))) (.spC (.spT (.lf 9450562 19089162) (.lf 12600750 25487980)) (.spT (.lf 9413718 18991294) (.lf 12551624 25365166)))))) (.spC (.spC (.spC (.spC (.spT (.lf 9377640 18896352) (.lf 12503519 25245795)) (.spT (.lf 9350193 18811248) (.lf 12466924 25142108))) (.spC (.spT (.lf 9221261 18632545) (.lf 12424436 25038895)) (.spT (.lf 9189790 18545370) (.lf 12382032 24929855)))) (.spC (.spC (.spT (.lf 9162961 18467646) (.lf 12345885 24833493)) (.spT (.spC (.lf 9232339 18389996) (.lf 9124148 18326884)) (.lf 12309785 24737229))) (.spC (.spT (.spC (.lf 9106537 18270837) (.spT (.lf 7519040 15033888) (.lf 9079595 18225933))) (.lf 12261794 24629248)) (.spT (.spC (.lf 8978400 18044515) (.lf 8978400 18044515)) (.lf 12225906 24539527))))) (.spC (.spC (.spC (.spT (.spC (.lf 8952548 17963641) (.spT (.lf 7386917 14797410) (.lf 9005004 18033583))) (.lf 12190703 24439952)) (.spT (.spC (.spT (.lf 7365297 14765353) (.lf 8978648 17992055)) (.spT (.lf 7350996 14719316) (.lf 8961214 17939752))) (.lf 12155023 24344805))) (.spC (.spT (.spC (.spT (.lf 7336615 14681490) (.lf 8943684 17895626)) (.spT (.lf 7322356 14635587) (.lf 8926300 17843477))) (.lf 12119456 24255863)) (.spT (.spC (.spT (.lf 7300935 14601093) (.lf 8900187 17799598)) (.spT (.lf 7286717 14563991) (.lf 8882855 17756267))) (.lf 12084002 24167227)))) (.spC (.spC (.spT (.spC (.spT (.lf 7272510 14523704) (.lf 8865536 17709756)) (.spT (.lf 7258334 14486710) (.lf 8848255 17666552))) (.lf 12048687 24084699)) (.spT (.spC (.spT (.lf 7240644 14449434) (.lf 8826690 17621526)) (.spT (.lf 7230043 14380880) (.lf 8813767 17582756))) (.lf 12013457 23990752))) (.spC (.spT (.spC (.spT (.lf 7212399 14342547) (.lf 8792257 17536609)) (.spT (.lf 7201828 14338570) (.lf 8779372 17493657))) (.lf 11978284 23908663)) (.spT (.spC (.spT (.lf 7146549 14235855) (.lf 8753668 17450092)) (.spT (.lf 7166677 14199283) (.lf 8736520 17407224))) (.lf 11954912 23826860))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p0 c4_B8_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p2 c4_B8_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p5 c4_B8_sub_4_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p7 c4_B8_sub_4_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p9 c4_B8_sub_4_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p11 c4_B8_sub_4_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B8_sub_4_p13 c4_B8_sub_4_p14)))))

private theorem c4_B8_sub_5_p0 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 27954941 59384503) (.lf 27954941 59384503)) (.spC (.lf 27068762 56913942) (.lf 27068762 56913942))) (.spC (.spC (.lf 26448773 55100331) (.lf 26448773 55100331)) (.spC (.lf 25936200 53613869) (.lf 25936200 53613869)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_5_p1 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 25551117 52350304) (.lf 25551117 52350304)) (.spC (.lf 25254011 51310433) (.lf 25254011 51310433))) (.spC (.spC (.lf 25008150 50451216) (.lf 25008150 50451216)) (.spC (.lf 24813534 49745733) (.lf 24813534 49745733)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_5 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 27954941 59384503) (.lf 27954941 59384503)) (.spC (.lf 27068762 56913942) (.lf 27068762 56913942))) (.spC (.spC (.lf 26448773 55100331) (.lf 26448773 55100331)) (.spC (.lf 25936200 53613869) (.lf 25936200 53613869)))) (.spC (.spC (.spC (.lf 25551117 52350304) (.lf 25551117 52350304)) (.spC (.lf 25254011 51310433) (.lf 25254011 51310433))) (.spC (.spC (.lf 25008150 50451216) (.lf 25008150 50451216)) (.spC (.lf 24813534 49745733) (.lf 24813534 49745733))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B8_sub_5_p0 c4_B8_sub_5_p1)

private theorem c4_B8_sub_6_p0 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 46022946 98098571) (.lf 46022946 98098571)) (.spC (.lf 45310793 95606033) (.lf 45310793 95606033))) (.spC (.spC (.lf 44784239 93587977) (.lf 44784239 93587977)) (.spC (.lf 44435723 92063222) (.lf 44435723 92063222)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_6_p1 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 44225992 90874993) (.lf 44225992 90874993)) (.spC (.lf 44053571 89840467) (.lf 44053571 89840467))) (.spC (.spC (.lf 43967989 88983352) (.lf 43967989 88983352)) (.lf 43903646 88275574))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_6 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 46022946 98098571) (.lf 46022946 98098571)) (.spC (.lf 45310793 95606033) (.lf 45310793 95606033))) (.spC (.spC (.lf 44784239 93587977) (.lf 44784239 93587977)) (.spC (.lf 44435723 92063222) (.lf 44435723 92063222)))) (.spC (.spC (.spC (.lf 44225992 90874993) (.lf 44225992 90874993)) (.spC (.lf 44053571 89840467) (.lf 44053571 89840467))) (.spC (.spC (.lf 43967989 88983352) (.lf 43967989 88983352)) (.lf 43903646 88275574)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B8_sub_6_p0 c4_B8_sub_6_p1)

theorem c4_B8_sub_7 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 81791055 174576199) (.lf 81791055 174576199)) (.spC (.lf 81313675 170279782) (.lf 81313675 170279782))) (.spC (.spC (.lf 81472182 167825573) (.lf 81472182 167825573)) (.spC (.lf 81791055 166071768) (.lf 81791055 166071768)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_8 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 153476365 332459768) (.lf 153476365 332459768)) (.spC (.lf 154227228 327353901) (.lf 154227228 327353901))) (.spC (.spC (.lf 155434804 324628372) (.lf 155434804 324628372)) (.spC (.lf 156804944 322953756) (.lf 156804944 322953756)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_9 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 248695029 546764616) (.lf 294749664 654993008)) (.lf 295760565 651382650)) (.spC (.lf 302774649 644368565) (.lf 302774649 644368565))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_10 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 481274056 1093101070) (.lf 570398881 1315913133)) (.spT (.lf 491839447 1083827152) (.lf 585632086 1308014434))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_11 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 933660078 2211234003) (.lf 1086440818 2635624947)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 10199234 20960538) (.lf 13321448 27309040)) (.spT (.lf 10159510 20738912) (.lf 13269563 27166357))) (.spC (.spT (.lf 10109854 20627593) (.lf 13204707 27023623)) (.spT (.lf 10019060 20498088) (.lf 13153227 26869182)))) (.spC (.spC (.spT (.lf 9980374 20331367) (.lf 13102440 26729043)) (.spT (.lf 9890482 20164853) (.lf 13051358 26588568))) (.spC (.spT (.lf 9842470 20069373) (.lf 12988002 26461906)) (.spT (.lf 9799260 19958055) (.lf 12930982 26322522))))) (.spC (.spC (.spC (.spT (.lf 9756252 19809780) (.lf 12874230 26196605)) (.spT (.lf 9718216 19709200) (.lf 12824038 26071125))) (.spC (.spT (.lf 9630429 19559113) (.lf 12774041 25946133)) (.spT (.lf 9602270 19453285) (.lf 12736690 25821630)))) (.spC (.spC (.spT (.lf 9515419 19317210) (.lf 12687226 25710382)) (.spT (.lf 9478322 19181477) (.lf 12637763 25599091))) (.spC (.spT (.lf 9450562 19089162) (.lf 12600750 25487980)) (.spT (.lf 9413718 18991294) (.lf 12551624 25365166)))))) (.spC (.spC (.spC (.spC (.spT (.lf 9377640 18896352) (.lf 12503519 25245795)) (.spT (.lf 9350193 18811248) (.lf 12466924 25142108))) (.spC (.spT (.lf 9221261 18632545) (.lf 12424436 25038895)) (.spT (.lf 9189790 18545370) (.lf 12382032 24929855)))) (.spC (.spC (.spT (.lf 9162961 18467646) (.lf 12345885 24833493)) (.spT (.spC (.lf 9232339 18389996) (.lf 9124148 18326884)) (.lf 12309785 24737229))) (.spC (.spT (.spC (.lf 9106537 18270837) (.spT (.lf 7519040 15033888) (.lf 9079595 18225933))) (.lf 12261794 24629248)) (.spT (.spC (.lf 8978400 18044515) (.lf 8978400 18044515)) (.lf 12225906 24539527))))) (.spC (.spC (.spC (.spT (.spC (.lf 8952548 17963641) (.spT (.lf 7386917 14797410) (.lf 9005004 18033583))) (.lf 12190703 24439952)) (.spT (.spC (.spT (.lf 7365297 14765353) (.lf 8978648 17992055)) (.spT (.lf 7350996 14719316) (.lf 8961214 17939752))) (.lf 12155023 24344805))) (.spC (.spT (.spC (.spT (.lf 7336615 14681490) (.lf 8943684 17895626)) (.spT (.lf 7322356 14635587) (.lf 8926300 17843477))) (.lf 12119456 24255863)) (.spT (.spC (.spT (.lf 7300935 14601093) (.lf 8900187 17799598)) (.spT (.lf 7286717 14563991) (.lf 8882855 17756267))) (.lf 12084002 24167227)))) (.spC (.spC (.spT (.spC (.spT (.lf 7272510 14523704) (.lf 8865536 17709756)) (.spT (.lf 7258334 14486710) (.lf 8848255 17666552))) (.lf 12048687 24084699)) (.spT (.spC (.spT (.lf 7240644 14449434) (.lf 8826690 17621526)) (.spT (.lf 7230043 14380880) (.lf 8813767 17582756))) (.lf 12013457 23990752))) (.spC (.spT (.spC (.spT (.lf 7212399 14342547) (.lf 8792257 17536609)) (.spT (.lf 7201828 14338570) (.lf 8779372 17493657))) (.lf 11978284 23908663)) (.spT (.spC (.spT (.lf 7146549 14235855) (.lf 8753668 17450092)) (.spT (.lf 7166677 14199283) (.lf 8736520 17407224))) (.lf 11954912 23826860))))))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 27954941 59384503) (.lf 27954941 59384503)) (.spC (.lf 27068762 56913942) (.lf 27068762 56913942))) (.spC (.spC (.lf 26448773 55100331) (.lf 26448773 55100331)) (.spC (.lf 25936200 53613869) (.lf 25936200 53613869)))) (.spC (.spC (.spC (.lf 25551117 52350304) (.lf 25551117 52350304)) (.spC (.lf 25254011 51310433) (.lf 25254011 51310433))) (.spC (.spC (.lf 25008150 50451216) (.lf 25008150 50451216)) (.spC (.lf 24813534 49745733) (.lf 24813534 49745733))))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 46022946 98098571) (.lf 46022946 98098571)) (.spC (.lf 45310793 95606033) (.lf 45310793 95606033))) (.spC (.spC (.lf 44784239 93587977) (.lf 44784239 93587977)) (.spC (.lf 44435723 92063222) (.lf 44435723 92063222)))) (.spC (.spC (.spC (.lf 44225992 90874993) (.lf 44225992 90874993)) (.spC (.lf 44053571 89840467) (.lf 44053571 89840467))) (.spC (.spC (.lf 43967989 88983352) (.lf 43967989 88983352)) (.lf 43903646 88275574)))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 81791055 174576199) (.lf 81791055 174576199)) (.spC (.lf 81313675 170279782) (.lf 81313675 170279782))) (.spC (.spC (.lf 81472182 167825573) (.lf 81472182 167825573)) (.spC (.lf 81791055 166071768) (.lf 81791055 166071768)))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 153476365 332459768) (.lf 153476365 332459768)) (.spC (.lf 154227228 327353901) (.lf 154227228 327353901))) (.spC (.spC (.lf 155434804 324628372) (.lf 155434804 324628372)) (.spC (.lf 156804944 322953756) (.lf 156804944 322953756)))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 248695029 546764616) (.lf 294749664 654993008)) (.lf 295760565 651382650)) (.spC (.lf 302774649 644368565) (.lf 302774649 644368565))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 481274056 1093101070) (.lf 570398881 1315913133)) (.spT (.lf 491839447 1083827152) (.lf 585632086 1308014434))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 933660078 2211234003) (.lf 1086440818 2635624947)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B8_sub_4, c4_B8_sub_5, c4_B8_sub_6, c4_B8_sub_7, c4_B8_sub_8, c4_B8_sub_9, c4_B8_sub_10, c4_B8_sub_11, c4_B8_bot_s0_2⟩
