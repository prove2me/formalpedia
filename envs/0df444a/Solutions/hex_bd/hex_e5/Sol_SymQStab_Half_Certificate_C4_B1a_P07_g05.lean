-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P07_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:37:21.561556+00:00
-- url     : https://prove2.me/submissions/c8207f9d-8b43-4cfa-9130-befbce813735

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_136_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 60261708 60261708) (.lf 63721356 66728360)) (.spT (.lf 60249055 60249055) (.lf 63721356 66728360))) (.spT (.lf 60231704 60231704) (.lf 63721356 66697367))) (.lf 85864673 85864673)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60211550 60211550) (.lf 63690333 66656258)) (.spT (.lf 60194723 60194723) (.lf 63690333 66656258))) (.lf 85899659 85899659)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60181142 60181142) (.lf 63721417 66651119)) (.spT (.lf 60170726 60170726) (.lf 63721417 66651119))) (.lf 85951145 85951145)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60163401 60163401) (.lf 63721447 66609714)) (.spT (.lf 60159093 60159093) (.lf 63783675 66609714))) (.lf 86018363 86018363)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60157732 60157732) (.lf 63783706 66604226)) (.spT (.lf 60159252 60159252) (.lf 63814850 66604226))) (.lf 86100606 86100606)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60163588 60163588) (.lf 63814850 66593853)) (.spT (.lf 60170678 60170678) (.lf 63846025 66593853))) (.lf 86197225 86197225)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60180462 60180462) (.lf 63877063 66619263)) (.spT (.lf 60192884 60192884) (.lf 63908283 66619263))) (.lf 86307620 86307620)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60207888 60207888) (.lf 63970724 66639812)) (.spT (.lf 60225421 60225421) (.lf 63970724 66639812))) (.lf 86431239 86431239)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60245434 60245434) (.lf 64031619 66664121)) (.spT (.lf 60267876 60267876) (.lf 64062930 66695432))) (.lf 86567573 86567573)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60292701 60292701) (.lf 64125430 66689304)) (.spT (.lf 60319863 60319863) (.lf 64156803 66752049))) (.lf 86716152 86716152)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60349319 60349319) (.lf 64187930 66740833)) (.spT (.lf 60381028 60381028) (.lf 64250798 66803701))) (.lf 86876542 86876542)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60414948 60414948) (.lf 64304584 66829267)) (.spT (.lf 60451041 60451041) (.lf 64398642 66891972))) (.lf 87048341 87048341)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p12 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60489269 60489269) (.lf 64429936 66885719)) (.spT (.lf 60529597 60529597) (.lf 64492794 66948577))) (.lf 87231179 87231179)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p13 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60571989 60571989) (.lf 64555837 66974090)) (.spT (.lf 60616413 60616413) (.lf 64618818 67037071))) (.lf 87424714 87424714)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p14 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60662835 60662835) (.lf 64713830 67094098)) (.spT (.lf 60711226 60711226) (.lf 64776966 67157233))) (.lf 87628627 87628627)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_136_p15 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60761556 60761556) (.lf 64840286 67177258)) (.spT (.lf 60813794 60813794) (.lf 64903607 67272239))) (.lf 87842628 87842628)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_136 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 60261708 60261708) (.lf 63721356 66728360)) (.spT (.lf 60249055 60249055) (.lf 63721356 66728360))) (.spT (.lf 60231704 60231704) (.lf 63721356 66697367))) (.lf 85864673 85864673)) (.spT (.spC (.spT (.lf 60211550 60211550) (.lf 63690333 66656258)) (.spT (.lf 60194723 60194723) (.lf 63690333 66656258))) (.lf 85899659 85899659))) (.spC (.spT (.spC (.spT (.lf 60181142 60181142) (.lf 63721417 66651119)) (.spT (.lf 60170726 60170726) (.lf 63721417 66651119))) (.lf 85951145 85951145)) (.spT (.spC (.spT (.lf 60163401 60163401) (.lf 63721447 66609714)) (.spT (.lf 60159093 60159093) (.lf 63783675 66609714))) (.lf 86018363 86018363)))) (.spC (.spC (.spT (.spC (.spT (.lf 60157732 60157732) (.lf 63783706 66604226)) (.spT (.lf 60159252 60159252) (.lf 63814850 66604226))) (.lf 86100606 86100606)) (.spT (.spC (.spT (.lf 60163588 60163588) (.lf 63814850 66593853)) (.spT (.lf 60170678 60170678) (.lf 63846025 66593853))) (.lf 86197225 86197225))) (.spC (.spT (.spC (.spT (.lf 60180462 60180462) (.lf 63877063 66619263)) (.spT (.lf 60192884 60192884) (.lf 63908283 66619263))) (.lf 86307620 86307620)) (.spT (.spC (.spT (.lf 60207888 60207888) (.lf 63970724 66639812)) (.spT (.lf 60225421 60225421) (.lf 63970724 66639812))) (.lf 86431239 86431239))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60245434 60245434) (.lf 64031619 66664121)) (.spT (.lf 60267876 60267876) (.lf 64062930 66695432))) (.lf 86567573 86567573)) (.spT (.spC (.spT (.lf 60292701 60292701) (.lf 64125430 66689304)) (.spT (.lf 60319863 60319863) (.lf 64156803 66752049))) (.lf 86716152 86716152))) (.spC (.spT (.spC (.spT (.lf 60349319 60349319) (.lf 64187930 66740833)) (.spT (.lf 60381028 60381028) (.lf 64250798 66803701))) (.lf 86876542 86876542)) (.spT (.spC (.spT (.lf 60414948 60414948) (.lf 64304584 66829267)) (.spT (.lf 60451041 60451041) (.lf 64398642 66891972))) (.lf 87048341 87048341)))) (.spC (.spC (.spT (.spC (.spT (.lf 60489269 60489269) (.lf 64429936 66885719)) (.spT (.lf 60529597 60529597) (.lf 64492794 66948577))) (.lf 87231179 87231179)) (.spT (.spC (.spT (.lf 60571989 60571989) (.lf 64555837 66974090)) (.spT (.lf 60616413 60616413) (.lf 64618818 67037071))) (.lf 87424714 87424714))) (.spC (.spT (.spC (.spT (.lf 60662835 60662835) (.lf 64713830 67094098)) (.spT (.lf 60711226 60711226) (.lf 64776966 67157233))) (.lf 87628627 87628627)) (.spT (.spC (.spT (.lf 60761556 60761556) (.lf 64840286 67177258)) (.spT (.lf 60813794 60813794) (.lf 64903607 67272239))) (.lf 87842628 87842628)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p0 c4_B1a_sub_136_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p2 c4_B1a_sub_136_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p4 c4_B1a_sub_136_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p6 c4_B1a_sub_136_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p8 c4_B1a_sub_136_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p10 c4_B1a_sub_136_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p12 c4_B1a_sub_136_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) c4_B1a_sub_136_p14 c4_B1a_sub_136_p15))))

private theorem c4_B1a_sub_137_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106361967 106361967) (.lf 113360989 119305371)) (.spT (.lf 106457205 106457205) (.lf 113527208 119360777))) (.lf 153030778 161765800)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106571626 106571626) (.lf 113749022 119493717)) (.spT (.lf 106704353 106704353) (.lf 113860214 119604909))) (.lf 153554600 162099488)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106854582 106854582) (.lf 114137790 119680782)) (.spT (.lf 107021571 107021571) (.lf 114361152 119904143))) (.lf 154230177 162585681)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107204638 107204638) (.lf 114584513 119989905)) (.spT (.lf 107403156 107403156) (.lf 114865083 120214361))) (.lf 159637488 159637488)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107616548 107616548) (.lf 115175438 120444063)) (.spT (.lf 107844279 107844279) (.lf 115512537 120724979))) (.lf 160449386 160449386)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108085859 108085859) (.lf 115795764 120924876)) (.spT (.lf 108340834 108340834) (.lf 116078330 121150929))) (.lf 161338349 161338349)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108608784 108608784) (.lf 116475542 121443290)) (.spT (.lf 108889325 108889325) (.lf 116873847 121784693))) (.lf 162299690 162299690)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_137_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109182100 109182100) (.lf 117216811 122042936)) (.spT (.lf 109486780 109486780) (.lf 117560555 122329390))) (.lf 163329439 163329439)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_137 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106361967 106361967) (.lf 113360989 119305371)) (.spT (.lf 106457205 106457205) (.lf 113527208 119360777))) (.lf 153030778 161765800)) (.spT (.spC (.spT (.lf 106571626 106571626) (.lf 113749022 119493717)) (.spT (.lf 106704353 106704353) (.lf 113860214 119604909))) (.lf 153554600 162099488))) (.spC (.spT (.spC (.spT (.lf 106854582 106854582) (.lf 114137790 119680782)) (.spT (.lf 107021571 107021571) (.lf 114361152 119904143))) (.lf 154230177 162585681)) (.spT (.spC (.spT (.lf 107204638 107204638) (.lf 114584513 119989905)) (.spT (.lf 107403156 107403156) (.lf 114865083 120214361))) (.lf 159637488 159637488)))) (.spC (.spC (.spT (.spC (.spT (.lf 107616548 107616548) (.lf 115175438 120444063)) (.spT (.lf 107844279 107844279) (.lf 115512537 120724979))) (.lf 160449386 160449386)) (.spT (.spC (.spT (.lf 108085859 108085859) (.lf 115795764 120924876)) (.spT (.lf 108340834 108340834) (.lf 116078330 121150929))) (.lf 161338349 161338349))) (.spC (.spT (.spC (.spT (.lf 108608784 108608784) (.lf 116475542 121443290)) (.spT (.lf 108889325 108889325) (.lf 116873847 121784693))) (.lf 162299690 162299690)) (.spT (.spC (.spT (.lf 109182100 109182100) (.lf 117216811 122042936)) (.spT (.lf 109486780 109486780) (.lf 117560555 122329390))) (.lf 163329439 163329439))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B1a_sub_137_p0 c4_B1a_sub_137_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B1a_sub_137_p2 c4_B1a_sub_137_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B1a_sub_137_p4 c4_B1a_sub_137_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B1a_sub_137_p6 c4_B1a_sub_137_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 60261708 60261708) (.lf 63721356 66728360)) (.spT (.lf 60249055 60249055) (.lf 63721356 66728360))) (.spT (.lf 60231704 60231704) (.lf 63721356 66697367))) (.lf 85864673 85864673)) (.spT (.spC (.spT (.lf 60211550 60211550) (.lf 63690333 66656258)) (.spT (.lf 60194723 60194723) (.lf 63690333 66656258))) (.lf 85899659 85899659))) (.spC (.spT (.spC (.spT (.lf 60181142 60181142) (.lf 63721417 66651119)) (.spT (.lf 60170726 60170726) (.lf 63721417 66651119))) (.lf 85951145 85951145)) (.spT (.spC (.spT (.lf 60163401 60163401) (.lf 63721447 66609714)) (.spT (.lf 60159093 60159093) (.lf 63783675 66609714))) (.lf 86018363 86018363)))) (.spC (.spC (.spT (.spC (.spT (.lf 60157732 60157732) (.lf 63783706 66604226)) (.spT (.lf 60159252 60159252) (.lf 63814850 66604226))) (.lf 86100606 86100606)) (.spT (.spC (.spT (.lf 60163588 60163588) (.lf 63814850 66593853)) (.spT (.lf 60170678 60170678) (.lf 63846025 66593853))) (.lf 86197225 86197225))) (.spC (.spT (.spC (.spT (.lf 60180462 60180462) (.lf 63877063 66619263)) (.spT (.lf 60192884 60192884) (.lf 63908283 66619263))) (.lf 86307620 86307620)) (.spT (.spC (.spT (.lf 60207888 60207888) (.lf 63970724 66639812)) (.spT (.lf 60225421 60225421) (.lf 63970724 66639812))) (.lf 86431239 86431239))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60245434 60245434) (.lf 64031619 66664121)) (.spT (.lf 60267876 60267876) (.lf 64062930 66695432))) (.lf 86567573 86567573)) (.spT (.spC (.spT (.lf 60292701 60292701) (.lf 64125430 66689304)) (.spT (.lf 60319863 60319863) (.lf 64156803 66752049))) (.lf 86716152 86716152))) (.spC (.spT (.spC (.spT (.lf 60349319 60349319) (.lf 64187930 66740833)) (.spT (.lf 60381028 60381028) (.lf 64250798 66803701))) (.lf 86876542 86876542)) (.spT (.spC (.spT (.lf 60414948 60414948) (.lf 64304584 66829267)) (.spT (.lf 60451041 60451041) (.lf 64398642 66891972))) (.lf 87048341 87048341)))) (.spC (.spC (.spT (.spC (.spT (.lf 60489269 60489269) (.lf 64429936 66885719)) (.spT (.lf 60529597 60529597) (.lf 64492794 66948577))) (.lf 87231179 87231179)) (.spT (.spC (.spT (.lf 60571989 60571989) (.lf 64555837 66974090)) (.spT (.lf 60616413 60616413) (.lf 64618818 67037071))) (.lf 87424714 87424714))) (.spC (.spT (.spC (.spT (.lf 60662835 60662835) (.lf 64713830 67094098)) (.spT (.lf 60711226 60711226) (.lf 64776966 67157233))) (.lf 87628627 87628627)) (.spT (.spC (.spT (.lf 60761556 60761556) (.lf 64840286 67177258)) (.spT (.lf 60813794 60813794) (.lf 64903607 67272239))) (.lf 87842628 87842628)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106361967 106361967) (.lf 113360989 119305371)) (.spT (.lf 106457205 106457205) (.lf 113527208 119360777))) (.lf 153030778 161765800)) (.spT (.spC (.spT (.lf 106571626 106571626) (.lf 113749022 119493717)) (.spT (.lf 106704353 106704353) (.lf 113860214 119604909))) (.lf 153554600 162099488))) (.spC (.spT (.spC (.spT (.lf 106854582 106854582) (.lf 114137790 119680782)) (.spT (.lf 107021571 107021571) (.lf 114361152 119904143))) (.lf 154230177 162585681)) (.spT (.spC (.spT (.lf 107204638 107204638) (.lf 114584513 119989905)) (.spT (.lf 107403156 107403156) (.lf 114865083 120214361))) (.lf 159637488 159637488)))) (.spC (.spC (.spT (.spC (.spT (.lf 107616548 107616548) (.lf 115175438 120444063)) (.spT (.lf 107844279 107844279) (.lf 115512537 120724979))) (.lf 160449386 160449386)) (.spT (.spC (.spT (.lf 108085859 108085859) (.lf 115795764 120924876)) (.spT (.lf 108340834 108340834) (.lf 116078330 121150929))) (.lf 161338349 161338349))) (.spC (.spT (.spC (.spT (.lf 108608784 108608784) (.lf 116475542 121443290)) (.spT (.lf 108889325 108889325) (.lf 116873847 121784693))) (.lf 162299690 162299690)) (.spT (.spC (.spT (.lf 109182100 109182100) (.lf 117216811 122042936)) (.spT (.lf 109486780 109486780) (.lf 117560555 122329390))) (.lf 163329439 163329439))))) = true) :=
  ⟨c4_B1a_sub_136, c4_B1a_sub_137⟩
