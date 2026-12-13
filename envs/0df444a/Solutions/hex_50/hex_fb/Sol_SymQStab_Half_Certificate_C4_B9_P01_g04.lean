-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:10.053921+00:00
-- url     : https://prove2.me/submissions/a6e3df4c-6201-4bb7-8ed7-e0c33be6620b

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_52_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 66478337 108471349) (.spT (.lf 57165324 92819482) (.lf 66218656 107822146))) (.spC (.spT (.lf 56463791 91519064) (.lf 65703320 106404972)) (.spT (.lf 55804680 90286727) (.lf 64936355 104998870)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55152014 89527954) (.lf 64176889 104318721)) (.spT (.lf 54296944 88326969) (.lf 63181899 102888422))) (.spC (.spT (.lf 53661419 87696419) (.lf 62442379 102087436)) (.spT (.lf 53011451 86962072) (.lf 61686052 100937818)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52740586 86076000) (.lf 61370864 99980336)) (.spT (.lf 52483816 85187575) (.lf 61072077 99024218))) (.spC (.spT (.lf 52279199 84408171) (.lf 60833977 98190869)) (.spT (.lf 52075382 83631812) (.lf 60596808 97360776)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51874718 82924918) (.lf 60363308 96600980)) (.spT (.lf 51672477 82213399) (.lf 60127974 95836143))) (.spC (.spT (.lf 51521092 81548338) (.lf 59951817 95131172)) (.spT (.lf 51370299 80944707) (.lf 59776348 94487786)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p4 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51247407 80304202) (.lf 59633347 93814882)) (.spT (.lf 51097561 79762485) (.lf 59458980 93233660))) (.spC (.spT (.lf 50997907 79267356) (.lf 59343019 92712258)) (.spT (.lf 50848790 78901568) (.lf 59169501 92076027)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p5 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50749571 78407954) (.lf 59054047 91556706)) (.spT (.lf 50469605 77959872) (.lf 58996433 91095796))) (.spC (.spT (.lf 50371175 77496841) (.lf 58881374 90607147)) (.spT (.lf 50297461 77056465) (.lf 58795206 90147585)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p6 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50249130 76641788) (.lf 58738709 89720329)) (.spT (.lf 50175559 76259599) (.lf 58652708 89318991))) (.spC (.spT (.lf 50126607 76100282) (.lf 58595486 88918044)) (.spT (.lf 50102132 75734596) (.lf 58566875 88546100)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_52_p7 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49849086 75369779) (.lf 58538376 88175048)) (.spT (.lf 49800405 75039285) (.lf 58481209 87832050))) (.spC (.spT (.lf 49800452 74725332) (.lf 58481265 87518109)) (.spT (.lf 49800452 74411224) (.lf 58481265 87204001)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_52 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 66478337 108471349) (.spT (.lf 57165324 92819482) (.lf 66218656 107822146))) (.spC (.spT (.lf 56463791 91519064) (.lf 65703320 106404972)) (.spT (.lf 55804680 90286727) (.lf 64936355 104998870)))) (.spC (.spC (.spT (.lf 55152014 89527954) (.lf 64176889 104318721)) (.spT (.lf 54296944 88326969) (.lf 63181899 102888422))) (.spC (.spT (.lf 53661419 87696419) (.lf 62442379 102087436)) (.spT (.lf 53011451 86962072) (.lf 61686052 100937818))))) (.spC (.spC (.spC (.spT (.lf 52740586 86076000) (.lf 61370864 99980336)) (.spT (.lf 52483816 85187575) (.lf 61072077 99024218))) (.spC (.spT (.lf 52279199 84408171) (.lf 60833977 98190869)) (.spT (.lf 52075382 83631812) (.lf 60596808 97360776)))) (.spC (.spC (.spT (.lf 51874718 82924918) (.lf 60363308 96600980)) (.spT (.lf 51672477 82213399) (.lf 60127974 95836143))) (.spC (.spT (.lf 51521092 81548338) (.lf 59951817 95131172)) (.spT (.lf 51370299 80944707) (.lf 59776348 94487786)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51247407 80304202) (.lf 59633347 93814882)) (.spT (.lf 51097561 79762485) (.lf 59458980 93233660))) (.spC (.spT (.lf 50997907 79267356) (.lf 59343019 92712258)) (.spT (.lf 50848790 78901568) (.lf 59169501 92076027)))) (.spC (.spC (.spT (.lf 50749571 78407954) (.lf 59054047 91556706)) (.spT (.lf 50469605 77959872) (.lf 58996433 91095796))) (.spC (.spT (.lf 50371175 77496841) (.lf 58881374 90607147)) (.spT (.lf 50297461 77056465) (.lf 58795206 90147585))))) (.spC (.spC (.spC (.spT (.lf 50249130 76641788) (.lf 58738709 89720329)) (.spT (.lf 50175559 76259599) (.lf 58652708 89318991))) (.spC (.spT (.lf 50126607 76100282) (.lf 58595486 88918044)) (.spT (.lf 50102132 75734596) (.lf 58566875 88546100)))) (.spC (.spC (.spT (.lf 49849086 75369779) (.lf 58538376 88175048)) (.spT (.lf 49800405 75039285) (.lf 58481209 87832050))) (.spC (.spT (.lf 49800452 74725332) (.lf 58481265 87518109)) (.spT (.lf 49800452 74411224) (.lf 58481265 87204001))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B9_sub_52_p0 c4_B9_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B9_sub_52_p2 c4_B9_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B9_sub_52_p4 c4_B9_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B9_sub_52_p6 c4_B9_sub_52_p7)))

private theorem c4_B9_sub_53_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102743847 168470289) (.lf 121209331 198772622)) (.spT (.lf 101617052 164708190) (.lf 119330116 194074586))) (.spC (.spT (.lf 99152085 161512649) (.lf 116435476 189711866)) (.spT (.lf 96894262 159108505) (.lf 113784087 186665589)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_53_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95410759 155704666) (.lf 112558315 183844244)) (.spT (.lf 94761075 153376666) (.lf 111791867 180887946))) (.spC (.spT (.lf 94113558 150944077) (.lf 111027976 178267368)) (.spT (.lf 93746643 148886313) (.lf 110595118 176103080)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_53_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93410376 147267938) (.lf 110198416 173956617)) (.spT (.lf 93137246 145412670) (.lf 109876198 172023311))) (.spC (.spT (.lf 92482013 143816317) (.lf 109608311 170362080)) (.spT (.lf 92346607 142731400) (.lf 109447831 168810766)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_53_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92257391 141376591) (.lf 109342093 167430762)) (.spT (.lf 92593997 140547383) (.lf 109235314 166149409))) (.spC (.spT (.lf 92593997 139372809) (.lf 109235314 164974836)) (.spT (.lf 92470950 138386769) (.lf 109342093 164013822)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_53 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 102743847 168470289) (.lf 121209331 198772622)) (.spT (.lf 101617052 164708190) (.lf 119330116 194074586))) (.spC (.spT (.lf 99152085 161512649) (.lf 116435476 189711866)) (.spT (.lf 96894262 159108505) (.lf 113784087 186665589)))) (.spC (.spC (.spT (.lf 95410759 155704666) (.lf 112558315 183844244)) (.spT (.lf 94761075 153376666) (.lf 111791867 180887946))) (.spC (.spT (.lf 94113558 150944077) (.lf 111027976 178267368)) (.spT (.lf 93746643 148886313) (.lf 110595118 176103080))))) (.spC (.spC (.spC (.spT (.lf 93410376 147267938) (.lf 110198416 173956617)) (.spT (.lf 93137246 145412670) (.lf 109876198 172023311))) (.spC (.spT (.lf 92482013 143816317) (.lf 109608311 170362080)) (.spT (.lf 92346607 142731400) (.lf 109447831 168810766)))) (.spC (.spC (.spT (.lf 92257391 141376591) (.lf 109342093 167430762)) (.spT (.lf 92593997 140547383) (.lf 109235314 166149409))) (.spC (.spT (.lf 92593997 139372809) (.lf 109235314 164974836)) (.spT (.lf 92470950 138386769) (.lf 109342093 164013822)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B9_sub_53_p0 c4_B9_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B9_sub_53_p2 c4_B9_sub_53_p3))

private theorem c4_B9_sub_54_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 192061285 316147302) (.lf 227628189 375721867)) (.spT (.lf 185387340 305013763) (.lf 219718329 361659894))) (.spC (.spT (.lf 179911496 294736922) (.lf 213228440 350542803)) (.spT (.lf 178511407 286871141) (.lf 211569075 341416294)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_54_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 177338812 280192231) (.lf 210179332 333558077)) (.spT (.lf 176410466 274606138) (.lf 209564173 327406487))) (.spC (.spT (.lf 176001833 270723520) (.lf 209564973 322296150)) (.spT (.lf 176345586 266734380) (.lf 209974279 318407737)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_54 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 192061285 316147302) (.lf 227628189 375721867)) (.spT (.lf 185387340 305013763) (.lf 219718329 361659894))) (.spC (.spT (.lf 179911496 294736922) (.lf 213228440 350542803)) (.spT (.lf 178511407 286871141) (.lf 211569075 341416294)))) (.spC (.spC (.spT (.lf 177338812 280192231) (.lf 210179332 333558077)) (.spT (.lf 176410466 274606138) (.lf 209564173 327406487))) (.spC (.spT (.lf 176001833 270723520) (.lf 209564973 322296150)) (.spT (.lf 176345586 266734380) (.lf 209974279 318407737))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B9_sub_54_p0 c4_B9_sub_54_p1)

private theorem c4_B9_sub_55_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 365213278 603687899) (.lf 365213278 603687899)) (.lf 432845366 722044054)) (.spT (.spC (.lf 342787901 565981739) (.lf 342787901 565981739)) (.lf 410064031 678108622))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_55_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 342092676 544535344) (.lf 405443172 649063662)) (.spT (.lf 341173970 526912894) (.lf 406235053 630058513))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_55 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 365213278 603687899) (.lf 365213278 603687899)) (.lf 432845366 722044054)) (.spT (.spC (.lf 342787901 565981739) (.lf 342787901 565981739)) (.lf 410064031 678108622))) (.spC (.spT (.lf 342092676 544535344) (.lf 405443172 649063662)) (.spT (.lf 341173970 526912894) (.lf 406235053 630058513)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B9_sub_55_p0 c4_B9_sub_55_p1)

theorem c4_B9_sub_56 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 685889738 1156159544) (.lf 685889738 1156159544)) (.lf 812906356 1381614041)) (.spT (.spC (.lf 656347671 1057008088) (.lf 656347671 1057008088)) (.lf 777893535 1263636059))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_57 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1254022219 2148618012) (.lf 1231978860 2072690885)) (.spC (.lf 1681661132 2940327892) (.lf 1681661132 2940327892))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 66478337 108471349) (.spT (.lf 57165324 92819482) (.lf 66218656 107822146))) (.spC (.spT (.lf 56463791 91519064) (.lf 65703320 106404972)) (.spT (.lf 55804680 90286727) (.lf 64936355 104998870)))) (.spC (.spC (.spT (.lf 55152014 89527954) (.lf 64176889 104318721)) (.spT (.lf 54296944 88326969) (.lf 63181899 102888422))) (.spC (.spT (.lf 53661419 87696419) (.lf 62442379 102087436)) (.spT (.lf 53011451 86962072) (.lf 61686052 100937818))))) (.spC (.spC (.spC (.spT (.lf 52740586 86076000) (.lf 61370864 99980336)) (.spT (.lf 52483816 85187575) (.lf 61072077 99024218))) (.spC (.spT (.lf 52279199 84408171) (.lf 60833977 98190869)) (.spT (.lf 52075382 83631812) (.lf 60596808 97360776)))) (.spC (.spC (.spT (.lf 51874718 82924918) (.lf 60363308 96600980)) (.spT (.lf 51672477 82213399) (.lf 60127974 95836143))) (.spC (.spT (.lf 51521092 81548338) (.lf 59951817 95131172)) (.spT (.lf 51370299 80944707) (.lf 59776348 94487786)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51247407 80304202) (.lf 59633347 93814882)) (.spT (.lf 51097561 79762485) (.lf 59458980 93233660))) (.spC (.spT (.lf 50997907 79267356) (.lf 59343019 92712258)) (.spT (.lf 50848790 78901568) (.lf 59169501 92076027)))) (.spC (.spC (.spT (.lf 50749571 78407954) (.lf 59054047 91556706)) (.spT (.lf 50469605 77959872) (.lf 58996433 91095796))) (.spC (.spT (.lf 50371175 77496841) (.lf 58881374 90607147)) (.spT (.lf 50297461 77056465) (.lf 58795206 90147585))))) (.spC (.spC (.spC (.spT (.lf 50249130 76641788) (.lf 58738709 89720329)) (.spT (.lf 50175559 76259599) (.lf 58652708 89318991))) (.spC (.spT (.lf 50126607 76100282) (.lf 58595486 88918044)) (.spT (.lf 50102132 75734596) (.lf 58566875 88546100)))) (.spC (.spC (.spT (.lf 49849086 75369779) (.lf 58538376 88175048)) (.spT (.lf 49800405 75039285) (.lf 58481209 87832050))) (.spC (.spT (.lf 49800452 74725332) (.lf 58481265 87518109)) (.spT (.lf 49800452 74411224) (.lf 58481265 87204001))))))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 102743847 168470289) (.lf 121209331 198772622)) (.spT (.lf 101617052 164708190) (.lf 119330116 194074586))) (.spC (.spT (.lf 99152085 161512649) (.lf 116435476 189711866)) (.spT (.lf 96894262 159108505) (.lf 113784087 186665589)))) (.spC (.spC (.spT (.lf 95410759 155704666) (.lf 112558315 183844244)) (.spT (.lf 94761075 153376666) (.lf 111791867 180887946))) (.spC (.spT (.lf 94113558 150944077) (.lf 111027976 178267368)) (.spT (.lf 93746643 148886313) (.lf 110595118 176103080))))) (.spC (.spC (.spC (.spT (.lf 93410376 147267938) (.lf 110198416 173956617)) (.spT (.lf 93137246 145412670) (.lf 109876198 172023311))) (.spC (.spT (.lf 92482013 143816317) (.lf 109608311 170362080)) (.spT (.lf 92346607 142731400) (.lf 109447831 168810766)))) (.spC (.spC (.spT (.lf 92257391 141376591) (.lf 109342093 167430762)) (.spT (.lf 92593997 140547383) (.lf 109235314 166149409))) (.spC (.spT (.lf 92593997 139372809) (.lf 109235314 164974836)) (.spT (.lf 92470950 138386769) (.lf 109342093 164013822)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 192061285 316147302) (.lf 227628189 375721867)) (.spT (.lf 185387340 305013763) (.lf 219718329 361659894))) (.spC (.spT (.lf 179911496 294736922) (.lf 213228440 350542803)) (.spT (.lf 178511407 286871141) (.lf 211569075 341416294)))) (.spC (.spC (.spT (.lf 177338812 280192231) (.lf 210179332 333558077)) (.spT (.lf 176410466 274606138) (.lf 209564173 327406487))) (.spC (.spT (.lf 176001833 270723520) (.lf 209564973 322296150)) (.spT (.lf 176345586 266734380) (.lf 209974279 318407737))))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 365213278 603687899) (.lf 365213278 603687899)) (.lf 432845366 722044054)) (.spT (.spC (.lf 342787901 565981739) (.lf 342787901 565981739)) (.lf 410064031 678108622))) (.spC (.spT (.lf 342092676 544535344) (.lf 405443172 649063662)) (.spT (.lf 341173970 526912894) (.lf 406235053 630058513)))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 685889738 1156159544) (.lf 685889738 1156159544)) (.lf 812906356 1381614041)) (.spT (.spC (.lf 656347671 1057008088) (.lf 656347671 1057008088)) (.lf 777893535 1263636059))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1254022219 2148618012) (.lf 1231978860 2072690885)) (.spC (.lf 1681661132 2940327892) (.lf 1681661132 2940327892))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B9_sub_52, c4_B9_sub_53, c4_B9_sub_54, c4_B9_sub_55, c4_B9_sub_56, c4_B9_sub_57, c4_B9_bot_s1_1⟩
