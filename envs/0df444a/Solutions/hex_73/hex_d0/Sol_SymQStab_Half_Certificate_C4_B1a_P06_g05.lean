-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P06_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:19.279423+00:00
-- url     : https://prove2.me/submissions/203359ef-2c02-482d-8dc7-93776cccb286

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

private theorem c4_B1a_sub_119_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59368813 59368813) (.lf 62348479 66213602)) (.spT (.lf 59282138 59282138) (.lf 62226586 66091709))) (.lf 84429434 84429434)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.lf 62007136 65936550) (.spT (.lf 59115487 59115487) (.lf 62097966 65906273))) (.lf 84250782 84250782)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59035416 59035416) (.lf 62044726 65812159)) (.spT (.lf 58957452 58957452) (.lf 61953707 65690801))) (.lf 84083230 84083230)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58881552 58881552) (.lf 61885880 65652036)) (.spT (.lf 58807673 58807673) (.lf 61855722 65561559))) (.lf 83926314 83926314)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58735772 58735772) (.lf 61765361 65467738)) (.spT (.lf 58665809 58665809) (.lf 61705161 65377438))) (.lf 83779595 83779595)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58597745 58597745) (.lf 61644917 65313409)) (.spT (.lf 58531542 58531542) (.lf 61584805 65223241))) (.lf 83642660 83642660)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58467161 58467161) (.lf 61554573 65154450)) (.spT (.lf 58404568 58404568) (.lf 61494549 65094426))) (.lf 83515122 83515122)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58343726 58343726) (.lf 61434525 65030584)) (.spT (.lf 58284602 58284602) (.lf 61404557 64940680))) (.lf 83396612 83396612)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58227163 58227163) (.lf 61344775 64876472)) (.spT (.lf 58171376 58171376) (.lf 61284897 64816594))) (.lf 83286784 83286784)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58117209 58117209) (.lf 61255002 64752996)) (.spT (.lf 58064633 58064633) (.lf 61195212 64693206))) (.lf 83185310 83185310)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58013617 58013617) (.lf 61165346 64629636)) (.spT (.lf 57964133 57964133) (.lf 61135495 64569933))) (.lf 83091879 83091879)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57916152 57916152) (.lf 61105643 64530926)) (.spT (.lf 57869647 57869647) (.lf 61045970 64471252))) (.lf 83006198 83006198)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p12 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57824591 57824591) (.lf 61016438 64413024)) (.spT (.lf 57780958 57780958) (.lf 60956852 64383231))) (.lf 82927988 82927988)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p13 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57738723 57738723) (.lf 60947838 64340274)) (.spT (.lf 57697861 57697861) (.lf 60918194 64280986))) (.lf 82856986 82856986)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p14 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57658348 57658348) (.lf 60918108 64241852)) (.spT (.lf 57620160 57620160) (.lf 60858849 64182593))) (.lf 82792942 82792942)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_119_p15 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57583276 57583276) (.lf 60799445 64123786)) (.spT (.lf 57547671 57547671) (.lf 60799445 64064585))) (.lf 82735618 82735618)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_119 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59368813 59368813) (.lf 62348479 66213602)) (.spT (.lf 59282138 59282138) (.lf 62226586 66091709))) (.lf 84429434 84429434)) (.spT (.spC (.lf 62007136 65936550) (.spT (.lf 59115487 59115487) (.lf 62097966 65906273))) (.lf 84250782 84250782))) (.spC (.spT (.spC (.spT (.lf 59035416 59035416) (.lf 62044726 65812159)) (.spT (.lf 58957452 58957452) (.lf 61953707 65690801))) (.lf 84083230 84083230)) (.spT (.spC (.spT (.lf 58881552 58881552) (.lf 61885880 65652036)) (.spT (.lf 58807673 58807673) (.lf 61855722 65561559))) (.lf 83926314 83926314)))) (.spC (.spC (.spT (.spC (.spT (.lf 58735772 58735772) (.lf 61765361 65467738)) (.spT (.lf 58665809 58665809) (.lf 61705161 65377438))) (.lf 83779595 83779595)) (.spT (.spC (.spT (.lf 58597745 58597745) (.lf 61644917 65313409)) (.spT (.lf 58531542 58531542) (.lf 61584805 65223241))) (.lf 83642660 83642660))) (.spC (.spT (.spC (.spT (.lf 58467161 58467161) (.lf 61554573 65154450)) (.spT (.lf 58404568 58404568) (.lf 61494549 65094426))) (.lf 83515122 83515122)) (.spT (.spC (.spT (.lf 58343726 58343726) (.lf 61434525 65030584)) (.spT (.lf 58284602 58284602) (.lf 61404557 64940680))) (.lf 83396612 83396612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58227163 58227163) (.lf 61344775 64876472)) (.spT (.lf 58171376 58171376) (.lf 61284897 64816594))) (.lf 83286784 83286784)) (.spT (.spC (.spT (.lf 58117209 58117209) (.lf 61255002 64752996)) (.spT (.lf 58064633 58064633) (.lf 61195212 64693206))) (.lf 83185310 83185310))) (.spC (.spT (.spC (.spT (.lf 58013617 58013617) (.lf 61165346 64629636)) (.spT (.lf 57964133 57964133) (.lf 61135495 64569933))) (.lf 83091879 83091879)) (.spT (.spC (.spT (.lf 57916152 57916152) (.lf 61105643 64530926)) (.spT (.lf 57869647 57869647) (.lf 61045970 64471252))) (.lf 83006198 83006198)))) (.spC (.spC (.spT (.spC (.spT (.lf 57824591 57824591) (.lf 61016438 64413024)) (.spT (.lf 57780958 57780958) (.lf 60956852 64383231))) (.lf 82927988 82927988)) (.spT (.spC (.spT (.lf 57738723 57738723) (.lf 60947838 64340274)) (.spT (.lf 57697861 57697861) (.lf 60918194 64280986))) (.lf 82856986 82856986))) (.spC (.spT (.spC (.spT (.lf 57658348 57658348) (.lf 60918108 64241852)) (.spT (.lf 57620160 57620160) (.lf 60858849 64182593))) (.lf 82792942 82792942)) (.spT (.spC (.spT (.lf 57583276 57583276) (.lf 60799445 64123786)) (.spT (.lf 57547671 57547671) (.lf 60799445 64064585))) (.lf 82735618 82735618)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p0 c4_B1a_sub_119_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p2 c4_B1a_sub_119_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p4 c4_B1a_sub_119_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p6 c4_B1a_sub_119_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p8 c4_B1a_sub_119_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p10 c4_B1a_sub_119_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p12 c4_B1a_sub_119_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) c4_B1a_sub_119_p14 c4_B1a_sub_119_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59368813 59368813) (.lf 62348479 66213602)) (.spT (.lf 59282138 59282138) (.lf 62226586 66091709))) (.lf 84429434 84429434)) (.spT (.spC (.lf 62007136 65936550) (.spT (.lf 59115487 59115487) (.lf 62097966 65906273))) (.lf 84250782 84250782))) (.spC (.spT (.spC (.spT (.lf 59035416 59035416) (.lf 62044726 65812159)) (.spT (.lf 58957452 58957452) (.lf 61953707 65690801))) (.lf 84083230 84083230)) (.spT (.spC (.spT (.lf 58881552 58881552) (.lf 61885880 65652036)) (.spT (.lf 58807673 58807673) (.lf 61855722 65561559))) (.lf 83926314 83926314)))) (.spC (.spC (.spT (.spC (.spT (.lf 58735772 58735772) (.lf 61765361 65467738)) (.spT (.lf 58665809 58665809) (.lf 61705161 65377438))) (.lf 83779595 83779595)) (.spT (.spC (.spT (.lf 58597745 58597745) (.lf 61644917 65313409)) (.spT (.lf 58531542 58531542) (.lf 61584805 65223241))) (.lf 83642660 83642660))) (.spC (.spT (.spC (.spT (.lf 58467161 58467161) (.lf 61554573 65154450)) (.spT (.lf 58404568 58404568) (.lf 61494549 65094426))) (.lf 83515122 83515122)) (.spT (.spC (.spT (.lf 58343726 58343726) (.lf 61434525 65030584)) (.spT (.lf 58284602 58284602) (.lf 61404557 64940680))) (.lf 83396612 83396612))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58227163 58227163) (.lf 61344775 64876472)) (.spT (.lf 58171376 58171376) (.lf 61284897 64816594))) (.lf 83286784 83286784)) (.spT (.spC (.spT (.lf 58117209 58117209) (.lf 61255002 64752996)) (.spT (.lf 58064633 58064633) (.lf 61195212 64693206))) (.lf 83185310 83185310))) (.spC (.spT (.spC (.spT (.lf 58013617 58013617) (.lf 61165346 64629636)) (.spT (.lf 57964133 57964133) (.lf 61135495 64569933))) (.lf 83091879 83091879)) (.spT (.spC (.spT (.lf 57916152 57916152) (.lf 61105643 64530926)) (.spT (.lf 57869647 57869647) (.lf 61045970 64471252))) (.lf 83006198 83006198)))) (.spC (.spC (.spT (.spC (.spT (.lf 57824591 57824591) (.lf 61016438 64413024)) (.spT (.lf 57780958 57780958) (.lf 60956852 64383231))) (.lf 82927988 82927988)) (.spT (.spC (.spT (.lf 57738723 57738723) (.lf 60947838 64340274)) (.spT (.lf 57697861 57697861) (.lf 60918194 64280986))) (.lf 82856986 82856986))) (.spC (.spT (.spC (.spT (.lf 57658348 57658348) (.lf 60918108 64241852)) (.spT (.lf 57620160 57620160) (.lf 60858849 64182593))) (.lf 82792942 82792942)) (.spT (.spC (.spT (.lf 57583276 57583276) (.lf 60799445 64123786)) (.spT (.lf 57547671 57547671) (.lf 60799445 64064585))) (.lf 82735618 82735618)))))) = true) :=
  c4_B1a_sub_119
