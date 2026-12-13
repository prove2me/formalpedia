-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:45.051282+00:00
-- url     : https://prove2.me/submissions/a6d4c251-02f1-4a5b-8320-61484ced7dd2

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_103_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65837619 65837619) (.lf 71502229 79642634)) (.spT (.lf 65662838 65662838) (.lf 71397642 79433461))) (.spC (.spT (.lf 65497457 65497457) (.lf 71258398 79190038)) (.spT (.lf 65341083 65341083) (.lf 71119357 79016237)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65193342 65193342) (.lf 71014770 78807573)) (.spT (.lf 65053886 65053886) (.lf 70910796 78668940))) (.spC (.spT (.lf 64922383 64922383) (.lf 70841682 78461430)) (.spT (.lf 64798522 64798522) (.lf 70738011 78323202)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64682007 64682007) (.lf 70670241 78186313)) (.spT (.lf 64572560 64572560) (.lf 70601294 78013946))) (.spC (.spT (.lf 64469917 64469917) (.lf 85017998 85017998)) (.spT (.lf 64373829 64373829) (.lf 84930330 84930330)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64284059 64284059) (.lf 84850308 84850308)) (.spT (.lf 64200381 64200381) (.lf 84777660 84777660))) (.spC (.spT (.lf 60711099 66715320) (.lf 84712131 84712131)) (.spT (.lf 60681455 66617535) (.lf 84653479 84653479)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60653297 66522644) (.lf 84601471 84601471)) (.spT (.lf 60653297 66454032) (.lf 84555890 84555890))) (.spC (.spT (.lf 60623696 66356404) (.lf 84516527 84516527)) (.spT (.lf 60486538 66287825) (.lf 84483183 84483183)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60594109 66224551) (.lf 84455670 84455670)) (.spT (.lf 60457018 66156006) (.lf 84433808 84433808))) (.spC (.spT (.lf 60457018 66087460) (.lf 84417427 84417427)) (.spT (.lf 60319927 65916097) (.lf 84406362 84406362)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60349337 66013651) (.lf 84400459 84400459)) (.spT (.lf 60349337 65979362) (.lf 84399569 84399569))) (.spC (.spT (.lf 60349323 65910785) (.lf 84403550 84403550)) (.spT (.lf 60378805 65905559) (.lf 84412267 84412267)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_103_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60408315 65865971) (.lf 84425592 84425592)) (.spT (.lf 60437811 65826420) (.lf 84443400 84443400))) (.spC (.spT (.lf 60467337 65821202) (.lf 84465574 84465574)) (.spT (.lf 60496862 65781612) (.lf 84492001 84492001)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_103 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65837619 65837619) (.lf 71502229 79642634)) (.spT (.lf 65662838 65662838) (.lf 71397642 79433461))) (.spC (.spT (.lf 65497457 65497457) (.lf 71258398 79190038)) (.spT (.lf 65341083 65341083) (.lf 71119357 79016237)))) (.spC (.spC (.spT (.lf 65193342 65193342) (.lf 71014770 78807573)) (.spT (.lf 65053886 65053886) (.lf 70910796 78668940))) (.spC (.spT (.lf 64922383 64922383) (.lf 70841682 78461430)) (.spT (.lf 64798522 64798522) (.lf 70738011 78323202))))) (.spC (.spC (.spC (.spT (.lf 64682007 64682007) (.lf 70670241 78186313)) (.spT (.lf 64572560 64572560) (.lf 70601294 78013946))) (.spC (.spT (.lf 64469917 64469917) (.lf 85017998 85017998)) (.spT (.lf 64373829 64373829) (.lf 84930330 84930330)))) (.spC (.spC (.spT (.lf 64284059 64284059) (.lf 84850308 84850308)) (.spT (.lf 64200381 64200381) (.lf 84777660 84777660))) (.spC (.spT (.lf 60711099 66715320) (.lf 84712131 84712131)) (.spT (.lf 60681455 66617535) (.lf 84653479 84653479)))))) (.spC (.spC (.spC (.spC (.spT (.lf 60653297 66522644) (.lf 84601471 84601471)) (.spT (.lf 60653297 66454032) (.lf 84555890 84555890))) (.spC (.spT (.lf 60623696 66356404) (.lf 84516527 84516527)) (.spT (.lf 60486538 66287825) (.lf 84483183 84483183)))) (.spC (.spC (.spT (.lf 60594109 66224551) (.lf 84455670 84455670)) (.spT (.lf 60457018 66156006) (.lf 84433808 84433808))) (.spC (.spT (.lf 60457018 66087460) (.lf 84417427 84417427)) (.spT (.lf 60319927 65916097) (.lf 84406362 84406362))))) (.spC (.spC (.spC (.spT (.lf 60349337 66013651) (.lf 84400459 84400459)) (.spT (.lf 60349337 65979362) (.lf 84399569 84399569))) (.spC (.spT (.lf 60349323 65910785) (.lf 84403550 84403550)) (.spT (.lf 60378805 65905559) (.lf 84412267 84412267)))) (.spC (.spC (.spT (.lf 60408315 65865971) (.lf 84425592 84425592)) (.spT (.lf 60437811 65826420) (.lf 84443400 84443400))) (.spC (.spT (.lf 60467337 65821202) (.lf 84465574 84465574)) (.spT (.lf 60496862 65781612) (.lf 84492001 84492001))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B2a_sub_103_p0 c4_B2a_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B2a_sub_103_p2 c4_B2a_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B2a_sub_103_p4 c4_B2a_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B2a_sub_103_p6 c4_B2a_sub_103_p7)))

private theorem c4_B2a_sub_104_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109685751 122303930) (.lf 109685751 122303930)) (.lf 158200103 158200103)) (.spT (.spC (.lf 109471730 121844472) (.lf 109471730 121844472)) (.lf 157814655 157814655))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109364981 121426961) (.lf 109364981 121426961)) (.lf 157497588 157497588)) (.spT (.spC (.lf 109204856 121020529) (.lf 109204856 121020529)) (.lf 157243505 157243505))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109098445 121231356) (.lf 108938555 121018169)) (.lf 157047608 157047608)) (.spT (.spC (.lf 109098419 120416630) (.lf 109098419 120416630)) (.lf 156905617 156905617))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105416557 105416557) (.lf 108938555 120624311)) (.spT (.lf 105354939 105354939) (.lf 108938555 120517717))) (.lf 156813701 156813701)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105301678 105301678) (.lf 108938555 120543051)) (.spT (.lf 105256491 105256491) (.lf 108938555 120329864))) (.lf 156768424 156768424)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105219109 105219109) (.lf 109044006 120291022)) (.spT (.lf 105189275 105189275) (.lf 109044006 120184325))) (.lf 156766696 156766696)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105166746 105166746) (.lf 109097276 120155122)) (.spT (.lf 105151291 105151291) (.lf 109097276 120155122))) (.lf 156805733 156805733)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105142690 105142690) (.lf 109096963 120008494)) (.spT (.lf 105140733 105140733) (.lf 109203816 120008494))) (.lf 156883020 156883020)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105145221 105145221) (.lf 109149920 119976801)) (.spT (.lf 105155964 105155964) (.lf 109256930 119976801))) (.lf 156996279 156996279)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105172779 105172779) (.lf 109309106 119944863)) (.spT (.lf 105195495 105195495) (.lf 109416271 119944863))) (.lf 157143445 157143445)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105223946 105223946) (.lf 109522809 119902482)) (.spT (.lf 105257975 105257975) (.lf 109522809 119902482))) (.lf 157322644 157322644)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105297432 105297432) (.lf 109629345 119923002)) (.spT (.lf 105342172 105342172) (.lf 109736930 119923002))) (.lf 157532168 157532168)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_104_p12 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105392059 105392059) (.lf 109897835 119954323)) (.spT (.lf 105446961 105446961) (.lf 109951706 120008194))) (.lf 157770462 157770462)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_104 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 109685751 122303930) (.lf 109685751 122303930)) (.lf 158200103 158200103)) (.spT (.spC (.lf 109471730 121844472) (.lf 109471730 121844472)) (.lf 157814655 157814655))) (.spC (.spT (.spC (.lf 109364981 121426961) (.lf 109364981 121426961)) (.lf 157497588 157497588)) (.spT (.spC (.lf 109204856 121020529) (.lf 109204856 121020529)) (.lf 157243505 157243505)))) (.spC (.spC (.spT (.spC (.lf 109098445 121231356) (.lf 108938555 121018169)) (.lf 157047608 157047608)) (.spT (.spC (.lf 109098419 120416630) (.lf 109098419 120416630)) (.lf 156905617 156905617))) (.spC (.spT (.spC (.spT (.lf 105416557 105416557) (.lf 108938555 120624311)) (.spT (.lf 105354939 105354939) (.lf 108938555 120517717))) (.lf 156813701 156813701)) (.spT (.spC (.spT (.lf 105301678 105301678) (.lf 108938555 120543051)) (.spT (.lf 105256491 105256491) (.lf 108938555 120329864))) (.lf 156768424 156768424))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105219109 105219109) (.lf 109044006 120291022)) (.spT (.lf 105189275 105189275) (.lf 109044006 120184325))) (.lf 156766696 156766696)) (.spT (.spC (.spT (.lf 105166746 105166746) (.lf 109097276 120155122)) (.spT (.lf 105151291 105151291) (.lf 109097276 120155122))) (.lf 156805733 156805733))) (.spC (.spT (.spC (.spT (.lf 105142690 105142690) (.lf 109096963 120008494)) (.spT (.lf 105140733 105140733) (.lf 109203816 120008494))) (.lf 156883020 156883020)) (.spT (.spC (.spT (.lf 105145221 105145221) (.lf 109149920 119976801)) (.spT (.lf 105155964 105155964) (.lf 109256930 119976801))) (.lf 156996279 156996279)))) (.spC (.spC (.spT (.spC (.spT (.lf 105172779 105172779) (.lf 109309106 119944863)) (.spT (.lf 105195495 105195495) (.lf 109416271 119944863))) (.lf 157143445 157143445)) (.spT (.spC (.spT (.lf 105223946 105223946) (.lf 109522809 119902482)) (.spT (.lf 105257975 105257975) (.lf 109522809 119902482))) (.lf 157322644 157322644))) (.spC (.spT (.spC (.spT (.lf 105297432 105297432) (.lf 109629345 119923002)) (.spT (.lf 105342172 105342172) (.lf 109736930 119923002))) (.lf 157532168 157532168)) (.spT (.spC (.spT (.lf 105392059 105392059) (.lf 109897835 119954323)) (.spT (.lf 105446961 105446961) (.lf 109951706 120008194))) (.lf 157770462 157770462)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p0 c4_B2a_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p3 c4_B2a_sub_104_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p5 c4_B2a_sub_104_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p7 c4_B2a_sub_104_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p9 c4_B2a_sub_104_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B2a_sub_104_p11 c4_B2a_sub_104_p12))))

private theorem c4_B2a_sub_105_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199289469 199289469) (.lf 204465417 231594488)) (.spT (.lf 198879760 198879760) (.lf 204266036 230896654))) (.lf 301762089 301762089)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198553138 198553138) (.lf 204166345 230320062)) (.spT (.lf 198303056 198303056) (.lf 204166345 229822096))) (.lf 301058715 301058715)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198123694 198123694) (.lf 204165956 229452028)) (.spT (.lf 198009861 198009861) (.lf 204365337 229152957))) (.lf 300780799 300780799)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197956914 197956914) (.lf 204465320 228896922)) (.spT (.lf 197960689 197960689) (.lf 204664993 228697249))) (.lf 300868257 300868257)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198017442 198017442) (.lf 204859514 228528698)) (.spT (.lf 198123801 198123801) (.lf 205159895 228428571))) (.lf 301272959 301272959)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198276720 198276720) (.lf 205560794 228477463)) (.spT (.lf 198473444 198473444) (.lf 205862350 228477463))) (.lf 301955974 301955974)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198711473 198711473) (.lf 206362398 228522953)) (.spT (.lf 198988541 198988541) (.lf 206766239 228724874))) (.lf 302885535 302885535)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_105_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199302582 199302582) (.lf 207271583 228969998)) (.spT (.lf 199651719 199651719) (.lf 207880608 229173006))) (.lf 304035535 304035535)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_105 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 199289469 199289469) (.lf 204465417 231594488)) (.spT (.lf 198879760 198879760) (.lf 204266036 230896654))) (.lf 301762089 301762089)) (.spT (.spC (.spT (.lf 198553138 198553138) (.lf 204166345 230320062)) (.spT (.lf 198303056 198303056) (.lf 204166345 229822096))) (.lf 301058715 301058715))) (.spC (.spT (.spC (.spT (.lf 198123694 198123694) (.lf 204165956 229452028)) (.spT (.lf 198009861 198009861) (.lf 204365337 229152957))) (.lf 300780799 300780799)) (.spT (.spC (.spT (.lf 197956914 197956914) (.lf 204465320 228896922)) (.spT (.lf 197960689 197960689) (.lf 204664993 228697249))) (.lf 300868257 300868257)))) (.spC (.spC (.spT (.spC (.spT (.lf 198017442 198017442) (.lf 204859514 228528698)) (.spT (.lf 198123801 198123801) (.lf 205159895 228428571))) (.lf 301272959 301272959)) (.spT (.spC (.spT (.lf 198276720 198276720) (.lf 205560794 228477463)) (.spT (.lf 198473444 198473444) (.lf 205862350 228477463))) (.lf 301955974 301955974))) (.spC (.spT (.spC (.spT (.lf 198711473 198711473) (.lf 206362398 228522953)) (.spT (.lf 198988541 198988541) (.lf 206766239 228724874))) (.lf 302885535 302885535)) (.spT (.spC (.spT (.lf 199302582 199302582) (.lf 207271583 228969998)) (.spT (.lf 199651719 199651719) (.lf 207880608 229173006))) (.lf 304035535 304035535))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B2a_sub_105_p0 c4_B2a_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B2a_sub_105_p2 c4_B2a_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B2a_sub_105_p4 c4_B2a_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B2a_sub_105_p6 c4_B2a_sub_105_p7)))

private theorem c4_B2a_sub_106_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 353005714 407492900) (.lf 389523546 451618614)) (.spT (.lf 353178248 405567503) (.lf 389713929 449714785))) (.lf 532508204 628138879)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_106_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 353693154 404213367) (.lf 390282101 448425011)) (.spT (.lf 354732409 403318950) (.lf 391428865 447660501))) (.lf 536402518 624870972)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_106_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 355336450 403565374) (.lf 392942251 447310898)) (.spT (.lf 357499033 403586421) (.lf 394481692 447503328))) (.lf 540058621 624097138)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_106_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 358736874 404016896) (.lf 396702547 448181047)) (.spT (.lf 361015125 404705405) (.lf 399221909 449150032))) (.lf 546424735 625593677)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_106 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 353005714 407492900) (.lf 389523546 451618614)) (.spT (.lf 353178248 405567503) (.lf 389713929 449714785))) (.lf 532508204 628138879)) (.spT (.spC (.spT (.lf 353693154 404213367) (.lf 390282101 448425011)) (.spT (.lf 354732409 403318950) (.lf 391428865 447660501))) (.lf 536402518 624870972))) (.spC (.spT (.spC (.spT (.lf 355336450 403565374) (.lf 392942251 447310898)) (.spT (.lf 357499033 403586421) (.lf 394481692 447503328))) (.lf 540058621 624097138)) (.spT (.spC (.spT (.lf 358736874 404016896) (.lf 396702547 448181047)) (.spT (.lf 361015125 404705405) (.lf 399221909 449150032))) (.lf 546424735 625593677)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B2a_sub_106_p0 c4_B2a_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B2a_sub_106_p2 c4_B2a_sub_106_p3))

private theorem c4_B2a_sub_107_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 673911974 809449324) (.lf 742027808 899304254)) (.spT (.lf 675755858 802468399) (.lf 745661637 892763363))) (.spC (.lf 1008281949 1262107715) (.lf 1008281949 1262107715))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_107_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 682030360 801961926) (.lf 752585225 891625400)) (.spT (.lf 691153087 804197463) (.lf 761830743 893474504))) (.lf 1026145212 1248004784)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_107 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 673911974 809449324) (.lf 742027808 899304254)) (.spT (.lf 675755858 802468399) (.lf 745661637 892763363))) (.spC (.lf 1008281949 1262107715) (.lf 1008281949 1262107715))) (.spT (.spC (.spT (.lf 682030360 801961926) (.lf 752585225 891625400)) (.spT (.lf 691153087 804197463) (.lf 761830743 893474504))) (.lf 1026145212 1248004784))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B2a_sub_107_p0 c4_B2a_sub_107_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65837619 65837619) (.lf 71502229 79642634)) (.spT (.lf 65662838 65662838) (.lf 71397642 79433461))) (.spC (.spT (.lf 65497457 65497457) (.lf 71258398 79190038)) (.spT (.lf 65341083 65341083) (.lf 71119357 79016237)))) (.spC (.spC (.spT (.lf 65193342 65193342) (.lf 71014770 78807573)) (.spT (.lf 65053886 65053886) (.lf 70910796 78668940))) (.spC (.spT (.lf 64922383 64922383) (.lf 70841682 78461430)) (.spT (.lf 64798522 64798522) (.lf 70738011 78323202))))) (.spC (.spC (.spC (.spT (.lf 64682007 64682007) (.lf 70670241 78186313)) (.spT (.lf 64572560 64572560) (.lf 70601294 78013946))) (.spC (.spT (.lf 64469917 64469917) (.lf 85017998 85017998)) (.spT (.lf 64373829 64373829) (.lf 84930330 84930330)))) (.spC (.spC (.spT (.lf 64284059 64284059) (.lf 84850308 84850308)) (.spT (.lf 64200381 64200381) (.lf 84777660 84777660))) (.spC (.spT (.lf 60711099 66715320) (.lf 84712131 84712131)) (.spT (.lf 60681455 66617535) (.lf 84653479 84653479)))))) (.spC (.spC (.spC (.spC (.spT (.lf 60653297 66522644) (.lf 84601471 84601471)) (.spT (.lf 60653297 66454032) (.lf 84555890 84555890))) (.spC (.spT (.lf 60623696 66356404) (.lf 84516527 84516527)) (.spT (.lf 60486538 66287825) (.lf 84483183 84483183)))) (.spC (.spC (.spT (.lf 60594109 66224551) (.lf 84455670 84455670)) (.spT (.lf 60457018 66156006) (.lf 84433808 84433808))) (.spC (.spT (.lf 60457018 66087460) (.lf 84417427 84417427)) (.spT (.lf 60319927 65916097) (.lf 84406362 84406362))))) (.spC (.spC (.spC (.spT (.lf 60349337 66013651) (.lf 84400459 84400459)) (.spT (.lf 60349337 65979362) (.lf 84399569 84399569))) (.spC (.spT (.lf 60349323 65910785) (.lf 84403550 84403550)) (.spT (.lf 60378805 65905559) (.lf 84412267 84412267)))) (.spC (.spC (.spT (.lf 60408315 65865971) (.lf 84425592 84425592)) (.spT (.lf 60437811 65826420) (.lf 84443400 84443400))) (.spC (.spT (.lf 60467337 65821202) (.lf 84465574 84465574)) (.spT (.lf 60496862 65781612) (.lf 84492001 84492001))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 109685751 122303930) (.lf 109685751 122303930)) (.lf 158200103 158200103)) (.spT (.spC (.lf 109471730 121844472) (.lf 109471730 121844472)) (.lf 157814655 157814655))) (.spC (.spT (.spC (.lf 109364981 121426961) (.lf 109364981 121426961)) (.lf 157497588 157497588)) (.spT (.spC (.lf 109204856 121020529) (.lf 109204856 121020529)) (.lf 157243505 157243505)))) (.spC (.spC (.spT (.spC (.lf 109098445 121231356) (.lf 108938555 121018169)) (.lf 157047608 157047608)) (.spT (.spC (.lf 109098419 120416630) (.lf 109098419 120416630)) (.lf 156905617 156905617))) (.spC (.spT (.spC (.spT (.lf 105416557 105416557) (.lf 108938555 120624311)) (.spT (.lf 105354939 105354939) (.lf 108938555 120517717))) (.lf 156813701 156813701)) (.spT (.spC (.spT (.lf 105301678 105301678) (.lf 108938555 120543051)) (.spT (.lf 105256491 105256491) (.lf 108938555 120329864))) (.lf 156768424 156768424))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105219109 105219109) (.lf 109044006 120291022)) (.spT (.lf 105189275 105189275) (.lf 109044006 120184325))) (.lf 156766696 156766696)) (.spT (.spC (.spT (.lf 105166746 105166746) (.lf 109097276 120155122)) (.spT (.lf 105151291 105151291) (.lf 109097276 120155122))) (.lf 156805733 156805733))) (.spC (.spT (.spC (.spT (.lf 105142690 105142690) (.lf 109096963 120008494)) (.spT (.lf 105140733 105140733) (.lf 109203816 120008494))) (.lf 156883020 156883020)) (.spT (.spC (.spT (.lf 105145221 105145221) (.lf 109149920 119976801)) (.spT (.lf 105155964 105155964) (.lf 109256930 119976801))) (.lf 156996279 156996279)))) (.spC (.spC (.spT (.spC (.spT (.lf 105172779 105172779) (.lf 109309106 119944863)) (.spT (.lf 105195495 105195495) (.lf 109416271 119944863))) (.lf 157143445 157143445)) (.spT (.spC (.spT (.lf 105223946 105223946) (.lf 109522809 119902482)) (.spT (.lf 105257975 105257975) (.lf 109522809 119902482))) (.lf 157322644 157322644))) (.spC (.spT (.spC (.spT (.lf 105297432 105297432) (.lf 109629345 119923002)) (.spT (.lf 105342172 105342172) (.lf 109736930 119923002))) (.lf 157532168 157532168)) (.spT (.spC (.spT (.lf 105392059 105392059) (.lf 109897835 119954323)) (.spT (.lf 105446961 105446961) (.lf 109951706 120008194))) (.lf 157770462 157770462)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 199289469 199289469) (.lf 204465417 231594488)) (.spT (.lf 198879760 198879760) (.lf 204266036 230896654))) (.lf 301762089 301762089)) (.spT (.spC (.spT (.lf 198553138 198553138) (.lf 204166345 230320062)) (.spT (.lf 198303056 198303056) (.lf 204166345 229822096))) (.lf 301058715 301058715))) (.spC (.spT (.spC (.spT (.lf 198123694 198123694) (.lf 204165956 229452028)) (.spT (.lf 198009861 198009861) (.lf 204365337 229152957))) (.lf 300780799 300780799)) (.spT (.spC (.spT (.lf 197956914 197956914) (.lf 204465320 228896922)) (.spT (.lf 197960689 197960689) (.lf 204664993 228697249))) (.lf 300868257 300868257)))) (.spC (.spC (.spT (.spC (.spT (.lf 198017442 198017442) (.lf 204859514 228528698)) (.spT (.lf 198123801 198123801) (.lf 205159895 228428571))) (.lf 301272959 301272959)) (.spT (.spC (.spT (.lf 198276720 198276720) (.lf 205560794 228477463)) (.spT (.lf 198473444 198473444) (.lf 205862350 228477463))) (.lf 301955974 301955974))) (.spC (.spT (.spC (.spT (.lf 198711473 198711473) (.lf 206362398 228522953)) (.spT (.lf 198988541 198988541) (.lf 206766239 228724874))) (.lf 302885535 302885535)) (.spT (.spC (.spT (.lf 199302582 199302582) (.lf 207271583 228969998)) (.spT (.lf 199651719 199651719) (.lf 207880608 229173006))) (.lf 304035535 304035535))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 353005714 407492900) (.lf 389523546 451618614)) (.spT (.lf 353178248 405567503) (.lf 389713929 449714785))) (.lf 532508204 628138879)) (.spT (.spC (.spT (.lf 353693154 404213367) (.lf 390282101 448425011)) (.spT (.lf 354732409 403318950) (.lf 391428865 447660501))) (.lf 536402518 624870972))) (.spC (.spT (.spC (.spT (.lf 355336450 403565374) (.lf 392942251 447310898)) (.spT (.lf 357499033 403586421) (.lf 394481692 447503328))) (.lf 540058621 624097138)) (.spT (.spC (.spT (.lf 358736874 404016896) (.lf 396702547 448181047)) (.spT (.lf 361015125 404705405) (.lf 399221909 449150032))) (.lf 546424735 625593677)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 673911974 809449324) (.lf 742027808 899304254)) (.spT (.lf 675755858 802468399) (.lf 745661637 892763363))) (.spC (.lf 1008281949 1262107715) (.lf 1008281949 1262107715))) (.spT (.spC (.spT (.lf 682030360 801961926) (.lf 752585225 891625400)) (.spT (.lf 691153087 804197463) (.lf 761830743 893474504))) (.lf 1026145212 1248004784))) = true) :=
  ⟨c4_B2a_sub_103, c4_B2a_sub_104, c4_B2a_sub_105, c4_B2a_sub_106, c4_B2a_sub_107⟩
