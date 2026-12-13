-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:19.159453+00:00
-- url     : https://prove2.me/submissions/fa180199-d07d-44b2-8cf1-adbd5d86a60c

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_62_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51792896 81676776) (.lf 59725141 94508349)) (.spT (.lf 51534419 81303927) (.lf 59695979 94129234))) (.spC (.spT (.lf 51509293 80931634) (.lf 59666873 93750689)) (.spT (.lf 51742366 80785963) (.lf 59666873 93371944)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51691837 80448131) (.lf 59608604 93021821)) (.spT (.lf 51717077 80092723) (.lf 59637710 92672552))) (.spC (.spT (.lf 51717077 79772559) (.lf 59637710 92352389)) (.spT (.lf 51717077 79452396) (.lf 59637710 92032225)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51716904 79161706) (.lf 59637511 91741493)) (.spT (.lf 51716904 78841387) (.lf 59637511 91421175))) (.spC (.spT (.lf 51534247 78566804) (.lf 59695779 91158882)) (.spT (.lf 51559398 78327586) (.lf 59724914 90925810)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51351257 78028758) (.lf 59754190 90633157)) (.spT (.lf 51401405 77783034) (.lf 59812544 90399742))) (.spC (.spT (.lf 51635048 77783034) (.lf 59812544 90166099)) (.spT (.lf 51451651 77303187) (.lf 59871012 89932228)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p4 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51500357 77087861) (.lf 59927688 89728857)) (.spT (.lf 51525516 77081685) (.lf 59956964 89494650))) (.spC (.spT (.lf 51575834 76864346) (.lf 60015516 89289433)) (.spT (.lf 51626250 76676202) (.lf 60074182 89113435)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p5 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51701924 76481714) (.lf 60162239 88937177)) (.spT (.lf 51752439 76293202) (.lf 60221020 88760835))) (.spC (.spT (.lf 51803003 76104534) (.lf 60279858 88584348)) (.spT (.lf 51878923 75909557) (.lf 60368202 88407661)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p6 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51929046 75839038) (.lf 60426526 88231197)) (.spT (.lf 52030569 75696675) (.lf 60544662 88113061))) (.spC (.spT (.lf 52081479 75566101) (.lf 60603903 87935453)) (.spT (.lf 52157845 75488752) (.lf 60692765 87816970)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_62_p7 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52234162 75352288) (.lf 60781570 87698545)) (.spT (.lf 52336281 75209321) (.lf 60900400 87579715))) (.spC (.spT (.lf 52387341 75078364) (.lf 60959815 87460826)) (.spT (.lf 52489760 74934977) (.lf 61078993 87341648)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_62 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 51792896 81676776) (.lf 59725141 94508349)) (.spT (.lf 51534419 81303927) (.lf 59695979 94129234))) (.spC (.spT (.lf 51509293 80931634) (.lf 59666873 93750689)) (.spT (.lf 51742366 80785963) (.lf 59666873 93371944)))) (.spC (.spC (.spT (.lf 51691837 80448131) (.lf 59608604 93021821)) (.spT (.lf 51717077 80092723) (.lf 59637710 92672552))) (.spC (.spT (.lf 51717077 79772559) (.lf 59637710 92352389)) (.spT (.lf 51717077 79452396) (.lf 59637710 92032225))))) (.spC (.spC (.spC (.spT (.lf 51716904 79161706) (.lf 59637511 91741493)) (.spT (.lf 51716904 78841387) (.lf 59637511 91421175))) (.spC (.spT (.lf 51534247 78566804) (.lf 59695779 91158882)) (.spT (.lf 51559398 78327586) (.lf 59724914 90925810)))) (.spC (.spC (.spT (.lf 51351257 78028758) (.lf 59754190 90633157)) (.spT (.lf 51401405 77783034) (.lf 59812544 90399742))) (.spC (.spT (.lf 51635048 77783034) (.lf 59812544 90166099)) (.spT (.lf 51451651 77303187) (.lf 59871012 89932228)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51500357 77087861) (.lf 59927688 89728857)) (.spT (.lf 51525516 77081685) (.lf 59956964 89494650))) (.spC (.spT (.lf 51575834 76864346) (.lf 60015516 89289433)) (.spT (.lf 51626250 76676202) (.lf 60074182 89113435)))) (.spC (.spC (.spT (.lf 51701924 76481714) (.lf 60162239 88937177)) (.spT (.lf 51752439 76293202) (.lf 60221020 88760835))) (.spC (.spT (.lf 51803003 76104534) (.lf 60279858 88584348)) (.spT (.lf 51878923 75909557) (.lf 60368202 88407661))))) (.spC (.spC (.spC (.spT (.lf 51929046 75839038) (.lf 60426526 88231197)) (.spT (.lf 52030569 75696675) (.lf 60544662 88113061))) (.spC (.spT (.lf 52081479 75566101) (.lf 60603903 87935453)) (.spT (.lf 52157845 75488752) (.lf 60692765 87816970)))) (.spC (.spC (.spT (.lf 52234162 75352288) (.lf 60781570 87698545)) (.spT (.lf 52336281 75209321) (.lf 60900400 87579715))) (.spC (.spT (.lf 52387341 75078364) (.lf 60959815 87460826)) (.spT (.lf 52489760 74934977) (.lf 61078993 87341648))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B13_sub_62_p0 c4_B13_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B13_sub_62_p2 c4_B13_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B13_sub_62_p4 c4_B13_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B13_sub_62_p6 c4_B13_sub_62_p7)))

private theorem c4_B13_sub_63_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91759928 145611771) (.lf 107754778 170866797)) (.spT (.lf 91849625 144533762) (.lf 107860110 169813475))) (.spC (.spT (.lf 91939147 143456830) (.lf 107965237 168761183)) (.spT (.lf 92118891 142510288) (.lf 108176313 167864111)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_63_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92300401 141606493) (.lf 108389462 167010273)) (.spT (.lf 92480851 141610632) (.lf 108601367 166215629))) (.spC (.spT (.lf 92751527 140902073) (.lf 108919225 165579084)) (.spT (.lf 93023792 140136900) (.lf 109238948 164886350)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_63_p2 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93289107 139477216) (.lf 109550510 164297253)) (.spT (.lf 93562949 138868397) (.lf 109872087 163761292))) (.spC (.spT (.lf 93883014 138299250) (.lf 110247943 163277299)) (.spT (.lf 93818120 138256268) (.lf 110679442 162899738)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_63_p3 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94138516 137738608) (.lf 111057420 162466236)) (.spT (.lf 94506964 137315826) (.lf 111492087 162140236))) (.spC (.spT (.lf 94876225 136891659) (.lf 111927713 161813064)) (.spT (.lf 95340849 136989723) (.lf 112475841 161593813)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_63 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 91759928 145611771) (.lf 107754778 170866797)) (.spT (.lf 91849625 144533762) (.lf 107860110 169813475))) (.spC (.spT (.lf 91939147 143456830) (.lf 107965237 168761183)) (.spT (.lf 92118891 142510288) (.lf 108176313 167864111)))) (.spC (.spC (.spT (.lf 92300401 141606493) (.lf 108389462 167010273)) (.spT (.lf 92480851 141610632) (.lf 108601367 166215629))) (.spC (.spT (.lf 92751527 140902073) (.lf 108919225 165579084)) (.spT (.lf 93023792 140136900) (.lf 109238948 164886350))))) (.spC (.spC (.spC (.spT (.lf 93289107 139477216) (.lf 109550510 164297253)) (.spT (.lf 93562949 138868397) (.lf 109872087 163761292))) (.spC (.spT (.lf 93883014 138299250) (.lf 110247943 163277299)) (.spT (.lf 93818120 138256268) (.lf 110679442 162899738)))) (.spC (.spC (.spT (.lf 94138516 137738608) (.lf 111057420 162466236)) (.spT (.lf 94506964 137315826) (.lf 111492087 162140236))) (.spC (.spT (.lf 94876225 136891659) (.lf 111927713 161813064)) (.spT (.lf 95340849 136989723) (.lf 112475841 161593813)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B13_sub_63_p0 c4_B13_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B13_sub_63_p2 c4_B13_sub_63_p3))

private theorem c4_B13_sub_64_p0 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 171212157 271816150) (.lf 202918112 323338327)) (.spT (.lf 172217316 269532825) (.lf 204109412 320161526))) (.spC (.spT (.lf 173230375 266839917) (.lf 205310074 317365443)) (.spT (.lf 174247383 264939305) (.lf 206515417 314954757)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_64_p1 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 175602823 263726879) (.lf 208121865 313318418)) (.spT (.lf 177152260 262271094) (.lf 209958234 311890130))) (.spC (.spT (.lf 178539205 261265248) (.lf 211602021 310859472)) (.spT (.lf 180468411 260733417) (.lf 213888487 310028030)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_64 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 171212157 271816150) (.lf 202918112 323338327)) (.spT (.lf 172217316 269532825) (.lf 204109412 320161526))) (.spC (.spT (.lf 173230375 266839917) (.lf 205310074 317365443)) (.spT (.lf 174247383 264939305) (.lf 206515417 314954757)))) (.spC (.spC (.spT (.lf 175602823 263726879) (.lf 208121865 313318418)) (.spT (.lf 177152260 262271094) (.lf 209958234 311890130))) (.spC (.spT (.lf 178539205 261265248) (.lf 211602021 310859472)) (.spT (.lf 180468411 260733417) (.lf 213888487 310028030))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B13_sub_64_p0 c4_B13_sub_64_p1)

theorem c4_B13_sub_65 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 329457107 525025947) (.lf 390467682 625693397)) (.spT (.lf 332441711 515982238) (.lf 395837572 616487872))) (.spC (.spT (.lf 338327038 511095965) (.lf 402845217 610233655)) (.spT (.lf 344654020 508086583) (.lf 410378740 605872142)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_66 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 634911673 1021541418) (.lf 752487909 1218481613)) (.spT (.lf 657587090 998288618) (.lf 779362477 1191607044))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_67 :
    evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1206218114 1955163529) (.lf 1206218114 1955163529)) (.lf 1615668299 2668934798)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 51792896 81676776) (.lf 59725141 94508349)) (.spT (.lf 51534419 81303927) (.lf 59695979 94129234))) (.spC (.spT (.lf 51509293 80931634) (.lf 59666873 93750689)) (.spT (.lf 51742366 80785963) (.lf 59666873 93371944)))) (.spC (.spC (.spT (.lf 51691837 80448131) (.lf 59608604 93021821)) (.spT (.lf 51717077 80092723) (.lf 59637710 92672552))) (.spC (.spT (.lf 51717077 79772559) (.lf 59637710 92352389)) (.spT (.lf 51717077 79452396) (.lf 59637710 92032225))))) (.spC (.spC (.spC (.spT (.lf 51716904 79161706) (.lf 59637511 91741493)) (.spT (.lf 51716904 78841387) (.lf 59637511 91421175))) (.spC (.spT (.lf 51534247 78566804) (.lf 59695779 91158882)) (.spT (.lf 51559398 78327586) (.lf 59724914 90925810)))) (.spC (.spC (.spT (.lf 51351257 78028758) (.lf 59754190 90633157)) (.spT (.lf 51401405 77783034) (.lf 59812544 90399742))) (.spC (.spT (.lf 51635048 77783034) (.lf 59812544 90166099)) (.spT (.lf 51451651 77303187) (.lf 59871012 89932228)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51500357 77087861) (.lf 59927688 89728857)) (.spT (.lf 51525516 77081685) (.lf 59956964 89494650))) (.spC (.spT (.lf 51575834 76864346) (.lf 60015516 89289433)) (.spT (.lf 51626250 76676202) (.lf 60074182 89113435)))) (.spC (.spC (.spT (.lf 51701924 76481714) (.lf 60162239 88937177)) (.spT (.lf 51752439 76293202) (.lf 60221020 88760835))) (.spC (.spT (.lf 51803003 76104534) (.lf 60279858 88584348)) (.spT (.lf 51878923 75909557) (.lf 60368202 88407661))))) (.spC (.spC (.spC (.spT (.lf 51929046 75839038) (.lf 60426526 88231197)) (.spT (.lf 52030569 75696675) (.lf 60544662 88113061))) (.spC (.spT (.lf 52081479 75566101) (.lf 60603903 87935453)) (.spT (.lf 52157845 75488752) (.lf 60692765 87816970)))) (.spC (.spC (.spT (.lf 52234162 75352288) (.lf 60781570 87698545)) (.spT (.lf 52336281 75209321) (.lf 60900400 87579715))) (.spC (.spT (.lf 52387341 75078364) (.lf 60959815 87460826)) (.spT (.lf 52489760 74934977) (.lf 61078993 87341648))))))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 91759928 145611771) (.lf 107754778 170866797)) (.spT (.lf 91849625 144533762) (.lf 107860110 169813475))) (.spC (.spT (.lf 91939147 143456830) (.lf 107965237 168761183)) (.spT (.lf 92118891 142510288) (.lf 108176313 167864111)))) (.spC (.spC (.spT (.lf 92300401 141606493) (.lf 108389462 167010273)) (.spT (.lf 92480851 141610632) (.lf 108601367 166215629))) (.spC (.spT (.lf 92751527 140902073) (.lf 108919225 165579084)) (.spT (.lf 93023792 140136900) (.lf 109238948 164886350))))) (.spC (.spC (.spC (.spT (.lf 93289107 139477216) (.lf 109550510 164297253)) (.spT (.lf 93562949 138868397) (.lf 109872087 163761292))) (.spC (.spT (.lf 93883014 138299250) (.lf 110247943 163277299)) (.spT (.lf 93818120 138256268) (.lf 110679442 162899738)))) (.spC (.spC (.spT (.lf 94138516 137738608) (.lf 111057420 162466236)) (.spT (.lf 94506964 137315826) (.lf 111492087 162140236))) (.spC (.spT (.lf 94876225 136891659) (.lf 111927713 161813064)) (.spT (.lf 95340849 136989723) (.lf 112475841 161593813)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 171212157 271816150) (.lf 202918112 323338327)) (.spT (.lf 172217316 269532825) (.lf 204109412 320161526))) (.spC (.spT (.lf 173230375 266839917) (.lf 205310074 317365443)) (.spT (.lf 174247383 264939305) (.lf 206515417 314954757)))) (.spC (.spC (.spT (.lf 175602823 263726879) (.lf 208121865 313318418)) (.spT (.lf 177152260 262271094) (.lf 209958234 311890130))) (.spC (.spT (.lf 178539205 261265248) (.lf 211602021 310859472)) (.spT (.lf 180468411 260733417) (.lf 213888487 310028030))))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 329457107 525025947) (.lf 390467682 625693397)) (.spT (.lf 332441711 515982238) (.lf 395837572 616487872))) (.spC (.spT (.lf 338327038 511095965) (.lf 402845217 610233655)) (.spT (.lf 344654020 508086583) (.lf 410378740 605872142)))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 634911673 1021541418) (.lf 752487909 1218481613)) (.spT (.lf 657587090 998288618) (.lf 779362477 1191607044))) = true) ∧
    (evalC4Tree fn4_B13_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1206218114 1955163529) (.lf 1206218114 1955163529)) (.lf 1615668299 2668934798)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B13_sub_62, c4_B13_sub_63, c4_B13_sub_64, c4_B13_sub_65, c4_B13_sub_66, c4_B13_sub_67, c4_B13_bot_s1_2⟩
