-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:41.834153+00:00
-- url     : https://prove2.me/submissions/93fab973-47a4-4103-b9a2-d4d5f04e7b29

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_55_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64791534 90400619) (.lf 75052636 104766162)) (.spT (.lf 63787014 89241557) (.lf 73889029 103384379))) (.spC (.spT (.lf 62755160 88255596) (.lf 73024186 102518132)) (.spT (.lf 61782212 86780695) (.lf 71892029 101102935)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61275093 86393797) (.lf 71140244 100427322)) (.spT (.lf 60423882 85384754) (.lf 70311426 99529436))) (.spC (.spT (.lf 59666714 84512815) (.lf 69430358 98480250)) (.spT (.lf 58970215 83797849) (.lf 68619887 97602240)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58437684 83308160) (.lf 68000214 96987891)) (.spT (.lf 57869224 82779751) (.lf 67338733 96326410))) (.spC (.spT (.lf 57423235 81973660) (.lf 66819765 95546425)) (.spT (.lf 57199363 81375056) (.lf 66559259 94764907)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56920816 80727881) (.lf 66235131 94052527)) (.spT (.lf 56698686 80133684) (.lf 65976652 93406330))) (.spC (.spT (.lf 56477852 79541697) (.lf 65719683 92762648)) (.spT (.lf 56257451 78952123) (.lf 65463215 92121481)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56083615 78442425) (.lf 65260934 91571090)) (.spT (.lf 55946893 78060659) (.lf 65101839 91030166))) (.spC (.spT (.lf 55529797 77559535) (.lf 64911544 90491131)) (.spT (.lf 55647301 77369055) (.lf 64753223 90016169)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p5 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55512088 76928447) (.lf 64595884 89544831)) (.spT (.lf 55376824 76518476) (.lf 64438487 89104118))) (.spC (.spT (.lf 55268719 76103192) (.lf 64312691 88664265)) (.spT (.lf 54937024 75463073) (.lf 64218621 88256627)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p6 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54831442 75117270) (.lf 64095202 87886236)) (.spT (.lf 54724454 74766994) (.lf 63970138 87511045))) (.spC (.spT (.lf 54670960 74466914) (.lf 63907606 87198507)) (.spT (.lf 54867018 74354637) (.lf 63845257 86824414)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_55_p7 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54564389 73837006) (.lf 63783030 86543781)) (.spT (.lf 54733326 73793252) (.lf 63689689 86232644))) (.spC (.spT (.lf 54457818 73518965) (.lf 63658453 85952257)) (.spT (.lf 54404688 73251619) (.lf 63596348 85672781)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_55 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 64791534 90400619) (.lf 75052636 104766162)) (.spT (.lf 63787014 89241557) (.lf 73889029 103384379))) (.spC (.spT (.lf 62755160 88255596) (.lf 73024186 102518132)) (.spT (.lf 61782212 86780695) (.lf 71892029 101102935)))) (.spC (.spC (.spT (.lf 61275093 86393797) (.lf 71140244 100427322)) (.spT (.lf 60423882 85384754) (.lf 70311426 99529436))) (.spC (.spT (.lf 59666714 84512815) (.lf 69430358 98480250)) (.spT (.lf 58970215 83797849) (.lf 68619887 97602240))))) (.spC (.spC (.spC (.spT (.lf 58437684 83308160) (.lf 68000214 96987891)) (.spT (.lf 57869224 82779751) (.lf 67338733 96326410))) (.spC (.spT (.lf 57423235 81973660) (.lf 66819765 95546425)) (.spT (.lf 57199363 81375056) (.lf 66559259 94764907)))) (.spC (.spC (.spT (.lf 56920816 80727881) (.lf 66235131 94052527)) (.spT (.lf 56698686 80133684) (.lf 65976652 93406330))) (.spC (.spT (.lf 56477852 79541697) (.lf 65719683 92762648)) (.spT (.lf 56257451 78952123) (.lf 65463215 92121481)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56083615 78442425) (.lf 65260934 91571090)) (.spT (.lf 55946893 78060659) (.lf 65101839 91030166))) (.spC (.spT (.lf 55529797 77559535) (.lf 64911544 90491131)) (.spT (.lf 55647301 77369055) (.lf 64753223 90016169)))) (.spC (.spC (.spT (.lf 55512088 76928447) (.lf 64595884 89544831)) (.spT (.lf 55376824 76518476) (.lf 64438487 89104118))) (.spC (.spT (.lf 55268719 76103192) (.lf 64312691 88664265)) (.spT (.lf 54937024 75463073) (.lf 64218621 88256627))))) (.spC (.spC (.spC (.spT (.lf 54831442 75117270) (.lf 64095202 87886236)) (.spT (.lf 54724454 74766994) (.lf 63970138 87511045))) (.spC (.spT (.lf 54670960 74466914) (.lf 63907606 87198507)) (.spT (.lf 54867018 74354637) (.lf 63845257 86824414)))) (.spC (.spC (.spT (.lf 54564389 73837006) (.lf 63783030 86543781)) (.spT (.lf 54733326 73793252) (.lf 63689689 86232644))) (.spC (.spT (.lf 54457818 73518965) (.lf 63658453 85952257)) (.spT (.lf 54404688 73251619) (.lf 63596348 85672781))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B6_sub_55_p0 c4_B6_sub_55_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B6_sub_55_p2 c4_B6_sub_55_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B6_sub_55_p4 c4_B6_sub_55_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B6_sub_55_p6 c4_B6_sub_55_p7)))

private theorem c4_B6_sub_56_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 115189398 161569212) (.lf 135891640 190764681)) (.spT (.lf 112598677 158807685) (.lf 132225969 186182593))) (.spC (.spT (.lf 109614606 155080229) (.lf 129913607 184513780)) (.spT (.lf 107498494 153140459) (.lf 127405623 182005795)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_56_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 105848801 151790113) (.lf 124299509 178009541)) (.spT (.lf 104412867 149260763) (.lf 122613275 176082417))) (.spC (.spT (.lf 103327664 147146493) (.lf 121898073 173811697)) (.spT (.lf 102724584 145227013) (.lf 121186606 171736583)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_56_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102255400 143740569) (.lf 120633099 169893448)) (.spT (.lf 101856744 142196464) (.lf 120162794 168247382))) (.spC (.spT (.lf 101559496 140985784) (.lf 119812125 166726670)) (.spT (.lf 101262249 139658445) (.lf 119461455 165323992)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_56_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101064854 138484076) (.lf 119228583 164099592)) (.spT (.lf 100867461 137892809) (.lf 118995715 162993468))) (.spC (.spT (.lf 100867822 136964197) (.lf 118996140 162064945)) (.spT (.lf 100586293 136047243) (.lf 118938065 161135741)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_56 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 115189398 161569212) (.lf 135891640 190764681)) (.spT (.lf 112598677 158807685) (.lf 132225969 186182593))) (.spC (.spT (.lf 109614606 155080229) (.lf 129913607 184513780)) (.spT (.lf 107498494 153140459) (.lf 127405623 182005795)))) (.spC (.spC (.spT (.lf 105848801 151790113) (.lf 124299509 178009541)) (.spT (.lf 104412867 149260763) (.lf 122613275 176082417))) (.spC (.spT (.lf 103327664 147146493) (.lf 121898073 173811697)) (.spT (.lf 102724584 145227013) (.lf 121186606 171736583))))) (.spC (.spC (.spC (.spT (.lf 102255400 143740569) (.lf 120633099 169893448)) (.spT (.lf 101856744 142196464) (.lf 120162794 168247382))) (.spC (.spT (.lf 101559496 140985784) (.lf 119812125 166726670)) (.spT (.lf 101262249 139658445) (.lf 119461455 165323992)))) (.spC (.spC (.spT (.lf 101064854 138484076) (.lf 119228583 164099592)) (.spT (.lf 100867461 137892809) (.lf 118995715 162993468))) (.spC (.spT (.lf 100867822 136964197) (.lf 118996140 162064945)) (.spT (.lf 100586293 136047243) (.lf 118938065 161135741)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B6_sub_56_p0 c4_B6_sub_56_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B6_sub_56_p2 c4_B6_sub_56_p3))

private theorem c4_B6_sub_57_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 214438890 303309796) (.lf 214438890 303309796)) (.lf 255331888 362155817)) (.spT (.lf 204480216 291219295) (.lf 244611847 350461227))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_57_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 198047243 285885558) (.lf 235814392 341154557)) (.spT (.lf 195518074 279570623) (.lf 231725125 332976023))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_57_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 193841676 274029092) (.lf 229738283 326079172)) (.spT (.lf 192192042 268858022) (.lf 228842617 320705177))) (.spC (.spT (.lf 191817398 265607325) (.lf 228396530 316461240)) (.spT (.lf 192169606 262620851) (.lf 228285008 313004066)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_57 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 214438890 303309796) (.lf 214438890 303309796)) (.lf 255331888 362155817)) (.spT (.lf 204480216 291219295) (.lf 244611847 350461227))) (.spC (.spT (.lf 198047243 285885558) (.lf 235814392 341154557)) (.spT (.lf 195518074 279570623) (.lf 231725125 332976023)))) (.spC (.spC (.spT (.lf 193841676 274029092) (.lf 229738283 326079172)) (.spT (.lf 192192042 268858022) (.lf 228842617 320705177))) (.spC (.spT (.lf 191817398 265607325) (.lf 228396530 316461240)) (.spT (.lf 192169606 262620851) (.lf 228285008 313004066))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B6_sub_57_p0 c4_B6_sub_57_p1) c4_B6_sub_57_p2)

private theorem c4_B6_sub_58_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 406186963 582677679) (.lf 406186963 582677679)) (.lf 483645872 697921422)) (.spT (.spC (.lf 376939229 551100354) (.lf 376939229 551100354)) (.lf 450917956 663829843))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_58_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 371950122 531520109) (.lf 371950122 531520109)) (.lf 442880145 637050144)) (.spT (.spC (.lf 372587490 518443935) (.lf 372587490 518443935)) (.lf 441585174 620215518))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_58 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 406186963 582677679) (.lf 406186963 582677679)) (.lf 483645872 697921422)) (.spT (.spC (.lf 376939229 551100354) (.lf 376939229 551100354)) (.lf 450917956 663829843))) (.spC (.spT (.spC (.lf 371950122 531520109) (.lf 371950122 531520109)) (.lf 442880145 637050144)) (.spT (.spC (.lf 372587490 518443935) (.lf 372587490 518443935)) (.lf 441585174 620215518)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B6_sub_58_p0 c4_B6_sub_58_p1)

theorem c4_B6_sub_59 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 759835590 1120114406) (.lf 736090728 1094885490)) (.spC (.lf 1039030993 1565413403) (.lf 1039030993 1565413403))) (.spT (.spC (.lf 714502718 1040025032) (.lf 714502718 1040025032)) (.lf 844862336 1244640129))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_60 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1295751148 2003442580) (.lf 1417573905 2219401105)) (.spT (.lf 1216012616 1850312226) (.lf 1330338588 2050382677))) (.spC (.spT (.lf 1868620148 3053440129) (.lf 1970810312 3254170809)) (.lf 1839872145 2902513117))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 64791534 90400619) (.lf 75052636 104766162)) (.spT (.lf 63787014 89241557) (.lf 73889029 103384379))) (.spC (.spT (.lf 62755160 88255596) (.lf 73024186 102518132)) (.spT (.lf 61782212 86780695) (.lf 71892029 101102935)))) (.spC (.spC (.spT (.lf 61275093 86393797) (.lf 71140244 100427322)) (.spT (.lf 60423882 85384754) (.lf 70311426 99529436))) (.spC (.spT (.lf 59666714 84512815) (.lf 69430358 98480250)) (.spT (.lf 58970215 83797849) (.lf 68619887 97602240))))) (.spC (.spC (.spC (.spT (.lf 58437684 83308160) (.lf 68000214 96987891)) (.spT (.lf 57869224 82779751) (.lf 67338733 96326410))) (.spC (.spT (.lf 57423235 81973660) (.lf 66819765 95546425)) (.spT (.lf 57199363 81375056) (.lf 66559259 94764907)))) (.spC (.spC (.spT (.lf 56920816 80727881) (.lf 66235131 94052527)) (.spT (.lf 56698686 80133684) (.lf 65976652 93406330))) (.spC (.spT (.lf 56477852 79541697) (.lf 65719683 92762648)) (.spT (.lf 56257451 78952123) (.lf 65463215 92121481)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56083615 78442425) (.lf 65260934 91571090)) (.spT (.lf 55946893 78060659) (.lf 65101839 91030166))) (.spC (.spT (.lf 55529797 77559535) (.lf 64911544 90491131)) (.spT (.lf 55647301 77369055) (.lf 64753223 90016169)))) (.spC (.spC (.spT (.lf 55512088 76928447) (.lf 64595884 89544831)) (.spT (.lf 55376824 76518476) (.lf 64438487 89104118))) (.spC (.spT (.lf 55268719 76103192) (.lf 64312691 88664265)) (.spT (.lf 54937024 75463073) (.lf 64218621 88256627))))) (.spC (.spC (.spC (.spT (.lf 54831442 75117270) (.lf 64095202 87886236)) (.spT (.lf 54724454 74766994) (.lf 63970138 87511045))) (.spC (.spT (.lf 54670960 74466914) (.lf 63907606 87198507)) (.spT (.lf 54867018 74354637) (.lf 63845257 86824414)))) (.spC (.spC (.spT (.lf 54564389 73837006) (.lf 63783030 86543781)) (.spT (.lf 54733326 73793252) (.lf 63689689 86232644))) (.spC (.spT (.lf 54457818 73518965) (.lf 63658453 85952257)) (.spT (.lf 54404688 73251619) (.lf 63596348 85672781))))))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 115189398 161569212) (.lf 135891640 190764681)) (.spT (.lf 112598677 158807685) (.lf 132225969 186182593))) (.spC (.spT (.lf 109614606 155080229) (.lf 129913607 184513780)) (.spT (.lf 107498494 153140459) (.lf 127405623 182005795)))) (.spC (.spC (.spT (.lf 105848801 151790113) (.lf 124299509 178009541)) (.spT (.lf 104412867 149260763) (.lf 122613275 176082417))) (.spC (.spT (.lf 103327664 147146493) (.lf 121898073 173811697)) (.spT (.lf 102724584 145227013) (.lf 121186606 171736583))))) (.spC (.spC (.spC (.spT (.lf 102255400 143740569) (.lf 120633099 169893448)) (.spT (.lf 101856744 142196464) (.lf 120162794 168247382))) (.spC (.spT (.lf 101559496 140985784) (.lf 119812125 166726670)) (.spT (.lf 101262249 139658445) (.lf 119461455 165323992)))) (.spC (.spC (.spT (.lf 101064854 138484076) (.lf 119228583 164099592)) (.spT (.lf 100867461 137892809) (.lf 118995715 162993468))) (.spC (.spT (.lf 100867822 136964197) (.lf 118996140 162064945)) (.spT (.lf 100586293 136047243) (.lf 118938065 161135741)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 214438890 303309796) (.lf 214438890 303309796)) (.lf 255331888 362155817)) (.spT (.lf 204480216 291219295) (.lf 244611847 350461227))) (.spC (.spT (.lf 198047243 285885558) (.lf 235814392 341154557)) (.spT (.lf 195518074 279570623) (.lf 231725125 332976023)))) (.spC (.spC (.spT (.lf 193841676 274029092) (.lf 229738283 326079172)) (.spT (.lf 192192042 268858022) (.lf 228842617 320705177))) (.spC (.spT (.lf 191817398 265607325) (.lf 228396530 316461240)) (.spT (.lf 192169606 262620851) (.lf 228285008 313004066))))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 406186963 582677679) (.lf 406186963 582677679)) (.lf 483645872 697921422)) (.spT (.spC (.lf 376939229 551100354) (.lf 376939229 551100354)) (.lf 450917956 663829843))) (.spC (.spT (.spC (.lf 371950122 531520109) (.lf 371950122 531520109)) (.lf 442880145 637050144)) (.spT (.spC (.lf 372587490 518443935) (.lf 372587490 518443935)) (.lf 441585174 620215518)))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 759835590 1120114406) (.lf 736090728 1094885490)) (.spC (.lf 1039030993 1565413403) (.lf 1039030993 1565413403))) (.spT (.spC (.lf 714502718 1040025032) (.lf 714502718 1040025032)) (.lf 844862336 1244640129))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1295751148 2003442580) (.lf 1417573905 2219401105)) (.spT (.lf 1216012616 1850312226) (.lf 1330338588 2050382677))) (.spC (.spT (.lf 1868620148 3053440129) (.lf 1970810312 3254170809)) (.lf 1839872145 2902513117))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B6_sub_55, c4_B6_sub_56, c4_B6_sub_57, c4_B6_sub_58, c4_B6_sub_59, c4_B6_sub_60, c4_B6_bot_s1_1⟩
