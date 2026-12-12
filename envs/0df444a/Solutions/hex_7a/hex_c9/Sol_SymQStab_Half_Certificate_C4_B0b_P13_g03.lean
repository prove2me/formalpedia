-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P13_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:15:54.91133+00:00
-- url     : https://prove2.me/submissions/7368ff6d-6501-499f-97fb-0ce9455a731c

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_219_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62200628 62200628) (.lf 67331303 67763035)) (.spT (.lf 62100435 62100435) (.lf 67199925 67631657))) (.lf 88919062 88919062)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62002199 62002199) (.lf 67101679 67516438)) (.spT (.lf 61905900 61905900) (.lf 67003434 67418193))) (.lf 88637961 88637961)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61811519 61811519) (.lf 66905092 67320222)) (.spT (.lf 61719037 61719037) (.lf 66807182 67222313))) (.lf 88367890 88367890)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61628437 61628437) (.lf 66709352 67104017)) (.spT (.lf 61539699 61539699) (.lf 66611681 67006346))) (.lf 88108637 88108637)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61452808 61452808) (.lf 66546798 66909030)) (.spT (.lf 61367746 61367746) (.lf 66449412 66811644))) (.lf 87859998 87859998)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61284497 61284497) (.lf 66352106 66709442)) (.spT (.lf 61203045 61203045) (.lf 66254958 66612294))) (.lf 87621783 87621783)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61123375 61123375) (.lf 66190413 66530886)) (.spT (.lf 61045471 61045471) (.lf 66093549 66434022))) (.lf 87393807 87393807)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60969319 60969319) (.lf 66029036 66349221)) (.spT (.lf 60894905 60894905) (.lf 65964586 66284771))) (.lf 87175899 87175899)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60822214 60822214) (.lf 65901489 66190022)) (.spT (.lf 60751233 60751233) (.lf 65805048 66125728))) (.lf 86967895 86967895)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60681949 60681949) (.lf 65740816 66024460)) (.spT (.lf 60614350 60614350) (.lf 65676648 65960291))) (.lf 86769640 86769640)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60548422 60548422) (.lf 65580645 65879649)) (.spT (.lf 60484153 60484153) (.lf 65516601 65815605))) (.lf 86580988 86580988)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60421533 60421533) (.lf 65452635 65719774)) (.spT (.lf 60360549 60360549) (.lf 65388748 65655887))) (.lf 86401801 86401801)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p12 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60301191 60301191) (.lf 65324999 65592136)) (.spT (.lf 60243447 60243447) (.lf 65293118 65528373))) (.lf 86231948 86231948)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p13 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60187308 60187308) (.lf 65229402 65459737)) (.spT (.lf 60132764 60132764) (.lf 65165732 65396068))) (.lf 86071307 86071307)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p14 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60079804 60079804) (.lf 65102016 65349130)) (.spT (.lf 60028419 60028419) (.lf 65070228 65285554))) (.lf 85919763 85919763)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_219_p15 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59978600 59978600) (.lf 65006745 65222132)) (.spT (.lf 59930339 59930339) (.lf 64975003 65190390))) (.lf 85777208 85777208)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_219 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62200628 62200628) (.lf 67331303 67763035)) (.spT (.lf 62100435 62100435) (.lf 67199925 67631657))) (.lf 88919062 88919062)) (.spT (.spC (.spT (.lf 62002199 62002199) (.lf 67101679 67516438)) (.spT (.lf 61905900 61905900) (.lf 67003434 67418193))) (.lf 88637961 88637961))) (.spC (.spT (.spC (.spT (.lf 61811519 61811519) (.lf 66905092 67320222)) (.spT (.lf 61719037 61719037) (.lf 66807182 67222313))) (.lf 88367890 88367890)) (.spT (.spC (.spT (.lf 61628437 61628437) (.lf 66709352 67104017)) (.spT (.lf 61539699 61539699) (.lf 66611681 67006346))) (.lf 88108637 88108637)))) (.spC (.spC (.spT (.spC (.spT (.lf 61452808 61452808) (.lf 66546798 66909030)) (.spT (.lf 61367746 61367746) (.lf 66449412 66811644))) (.lf 87859998 87859998)) (.spT (.spC (.spT (.lf 61284497 61284497) (.lf 66352106 66709442)) (.spT (.lf 61203045 61203045) (.lf 66254958 66612294))) (.lf 87621783 87621783))) (.spC (.spT (.spC (.spT (.lf 61123375 61123375) (.lf 66190413 66530886)) (.spT (.lf 61045471 61045471) (.lf 66093549 66434022))) (.lf 87393807 87393807)) (.spT (.spC (.spT (.lf 60969319 60969319) (.lf 66029036 66349221)) (.spT (.lf 60894905 60894905) (.lf 65964586 66284771))) (.lf 87175899 87175899))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60822214 60822214) (.lf 65901489 66190022)) (.spT (.lf 60751233 60751233) (.lf 65805048 66125728))) (.lf 86967895 86967895)) (.spT (.spC (.spT (.lf 60681949 60681949) (.lf 65740816 66024460)) (.spT (.lf 60614350 60614350) (.lf 65676648 65960291))) (.lf 86769640 86769640))) (.spC (.spT (.spC (.spT (.lf 60548422 60548422) (.lf 65580645 65879649)) (.spT (.lf 60484153 60484153) (.lf 65516601 65815605))) (.lf 86580988 86580988)) (.spT (.spC (.spT (.lf 60421533 60421533) (.lf 65452635 65719774)) (.spT (.lf 60360549 60360549) (.lf 65388748 65655887))) (.lf 86401801 86401801)))) (.spC (.spC (.spT (.spC (.spT (.lf 60301191 60301191) (.lf 65324999 65592136)) (.spT (.lf 60243447 60243447) (.lf 65293118 65528373))) (.lf 86231948 86231948)) (.spT (.spC (.spT (.lf 60187308 60187308) (.lf 65229402 65459737)) (.spT (.lf 60132764 60132764) (.lf 65165732 65396068))) (.lf 86071307 86071307))) (.spC (.spT (.spC (.spT (.lf 60079804 60079804) (.lf 65102016 65349130)) (.spT (.lf 60028419 60028419) (.lf 65070228 65285554))) (.lf 85919763 85919763)) (.spT (.spC (.spT (.lf 59978600 59978600) (.lf 65006745 65222132)) (.spT (.lf 59930339 59930339) (.lf 64975003 65190390))) (.lf 85777208 85777208)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p0 c4_B0b_sub_219_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p2 c4_B0b_sub_219_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p4 c4_B0b_sub_219_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p6 c4_B0b_sub_219_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p8 c4_B0b_sub_219_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p10 c4_B0b_sub_219_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p12 c4_B0b_sub_219_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) c4_B0b_sub_219_p14 c4_B0b_sub_219_p15))))

private theorem c4_B0b_sub_220_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59883627 59883627) (.lf 64920004 65113376)) (.spT (.lf 59838455 59838455) (.lf 64888320 65081693))) (.lf 85643541 85643541)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59794817 59794817) (.lf 64825014 65003410)) (.spT (.lf 59752703 59752703) (.lf 64793361 64971757))) (.lf 85518670 85518670)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59712107 59712107) (.lf 64730118 64918586)) (.spT (.lf 59673022 59673022) (.lf 64730118 64886979))) (.lf 85402505 85402505)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59635440 59635440) (.lf 64666935 64818840)) (.spT (.lf 59599356 59599356) (.lf 64635360 64787264))) (.lf 85294967 85294967)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59564764 59564764) (.lf 64603815 64755801)) (.spT (.lf 59531656 59531656) (.lf 64572285 64724272))) (.lf 85195981 85195981)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59500029 59500029) (.lf 64540725 64661244)) (.spT (.lf 59469875 59469875) (.lf 64509226 64629745))) (.lf 85105478 85105478)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59441191 59441191) (.lf 64477758 64614780)) (.spT (.lf 59413970 59413970) (.lf 64446275 64551813))) (.lf 85023398 85023398)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59388209 59388209) (.lf 64414823 64530363)) (.spT (.lf 59363903 59363903) (.lf 64383370 64498911))) (.lf 84949683 84949683)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59341048 59341048) (.lf 64383492 64494212)) (.spT (.lf 59319640 59319640) (.lf 64352055 64462774))) (.lf 84884284 84884284)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59299676 59299676) (.lf 64352055 64431368)) (.spT (.lf 59281152 59281152) (.lf 64320648 64399961))) (.lf 84827156 84827156)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59264064 59264064) (.lf 64320648 64394987)) (.spT (.lf 59248411 59248411) (.lf 64289242 64363581))) (.lf 84778261 84778261)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59234189 59234189) (.lf 64289257 64332205)) (.spT (.lf 59221396 59221396) (.lf 64257866 64332205))) (.lf 84737565 84737565)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p12 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59210030 59210030) (.lf 64257912 64300910)) (.spT (.lf 59200088 59200088) (.lf 64257912 64300910))) (.lf 84705041 84705041)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p13 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59191570 59191570) (.lf 64257912 64295941)) (.spT (.lf 59184474 59184474) (.lf 64226536 64264565))) (.lf 84680667 84680667)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p14 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59178799 59178799) (.lf 64226536 64259596)) (.spT (.lf 59174543 59174543) (.lf 64226536 64259596))) (.lf 84664427 84664427)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_220_p15 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59171706 59171706) (.lf 64257912 64259596)) (.spT (.lf 59170288 59170288) (.lf 64226536 64228220))) (.lf 84656310 84656310)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_220 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59883627 59883627) (.lf 64920004 65113376)) (.spT (.lf 59838455 59838455) (.lf 64888320 65081693))) (.lf 85643541 85643541)) (.spT (.spC (.spT (.lf 59794817 59794817) (.lf 64825014 65003410)) (.spT (.lf 59752703 59752703) (.lf 64793361 64971757))) (.lf 85518670 85518670))) (.spC (.spT (.spC (.spT (.lf 59712107 59712107) (.lf 64730118 64918586)) (.spT (.lf 59673022 59673022) (.lf 64730118 64886979))) (.lf 85402505 85402505)) (.spT (.spC (.spT (.lf 59635440 59635440) (.lf 64666935 64818840)) (.spT (.lf 59599356 59599356) (.lf 64635360 64787264))) (.lf 85294967 85294967)))) (.spC (.spC (.spT (.spC (.spT (.lf 59564764 59564764) (.lf 64603815 64755801)) (.spT (.lf 59531656 59531656) (.lf 64572285 64724272))) (.lf 85195981 85195981)) (.spT (.spC (.spT (.lf 59500029 59500029) (.lf 64540725 64661244)) (.spT (.lf 59469875 59469875) (.lf 64509226 64629745))) (.lf 85105478 85105478))) (.spC (.spT (.spC (.spT (.lf 59441191 59441191) (.lf 64477758 64614780)) (.spT (.lf 59413970 59413970) (.lf 64446275 64551813))) (.lf 85023398 85023398)) (.spT (.spC (.spT (.lf 59388209 59388209) (.lf 64414823 64530363)) (.spT (.lf 59363903 59363903) (.lf 64383370 64498911))) (.lf 84949683 84949683))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59341048 59341048) (.lf 64383492 64494212)) (.spT (.lf 59319640 59319640) (.lf 64352055 64462774))) (.lf 84884284 84884284)) (.spT (.spC (.spT (.lf 59299676 59299676) (.lf 64352055 64431368)) (.spT (.lf 59281152 59281152) (.lf 64320648 64399961))) (.lf 84827156 84827156))) (.spC (.spT (.spC (.spT (.lf 59264064 59264064) (.lf 64320648 64394987)) (.spT (.lf 59248411 59248411) (.lf 64289242 64363581))) (.lf 84778261 84778261)) (.spT (.spC (.spT (.lf 59234189 59234189) (.lf 64289257 64332205)) (.spT (.lf 59221396 59221396) (.lf 64257866 64332205))) (.lf 84737565 84737565)))) (.spC (.spC (.spT (.spC (.spT (.lf 59210030 59210030) (.lf 64257912 64300910)) (.spT (.lf 59200088 59200088) (.lf 64257912 64300910))) (.lf 84705041 84705041)) (.spT (.spC (.spT (.lf 59191570 59191570) (.lf 64257912 64295941)) (.spT (.lf 59184474 59184474) (.lf 64226536 64264565))) (.lf 84680667 84680667))) (.spC (.spT (.spC (.spT (.lf 59178799 59178799) (.lf 64226536 64259596)) (.spT (.lf 59174543 59174543) (.lf 64226536 64259596))) (.lf 84664427 84664427)) (.spT (.spC (.spT (.lf 59171706 59171706) (.lf 64257912 64259596)) (.spT (.lf 59170288 59170288) (.lf 64226536 64228220))) (.lf 84656310 84656310)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p0 c4_B0b_sub_220_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p2 c4_B0b_sub_220_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p4 c4_B0b_sub_220_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p6 c4_B0b_sub_220_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p8 c4_B0b_sub_220_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p10 c4_B0b_sub_220_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p12 c4_B0b_sub_220_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) c4_B0b_sub_220_p14 c4_B0b_sub_220_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62200628 62200628) (.lf 67331303 67763035)) (.spT (.lf 62100435 62100435) (.lf 67199925 67631657))) (.lf 88919062 88919062)) (.spT (.spC (.spT (.lf 62002199 62002199) (.lf 67101679 67516438)) (.spT (.lf 61905900 61905900) (.lf 67003434 67418193))) (.lf 88637961 88637961))) (.spC (.spT (.spC (.spT (.lf 61811519 61811519) (.lf 66905092 67320222)) (.spT (.lf 61719037 61719037) (.lf 66807182 67222313))) (.lf 88367890 88367890)) (.spT (.spC (.spT (.lf 61628437 61628437) (.lf 66709352 67104017)) (.spT (.lf 61539699 61539699) (.lf 66611681 67006346))) (.lf 88108637 88108637)))) (.spC (.spC (.spT (.spC (.spT (.lf 61452808 61452808) (.lf 66546798 66909030)) (.spT (.lf 61367746 61367746) (.lf 66449412 66811644))) (.lf 87859998 87859998)) (.spT (.spC (.spT (.lf 61284497 61284497) (.lf 66352106 66709442)) (.spT (.lf 61203045 61203045) (.lf 66254958 66612294))) (.lf 87621783 87621783))) (.spC (.spT (.spC (.spT (.lf 61123375 61123375) (.lf 66190413 66530886)) (.spT (.lf 61045471 61045471) (.lf 66093549 66434022))) (.lf 87393807 87393807)) (.spT (.spC (.spT (.lf 60969319 60969319) (.lf 66029036 66349221)) (.spT (.lf 60894905 60894905) (.lf 65964586 66284771))) (.lf 87175899 87175899))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60822214 60822214) (.lf 65901489 66190022)) (.spT (.lf 60751233 60751233) (.lf 65805048 66125728))) (.lf 86967895 86967895)) (.spT (.spC (.spT (.lf 60681949 60681949) (.lf 65740816 66024460)) (.spT (.lf 60614350 60614350) (.lf 65676648 65960291))) (.lf 86769640 86769640))) (.spC (.spT (.spC (.spT (.lf 60548422 60548422) (.lf 65580645 65879649)) (.spT (.lf 60484153 60484153) (.lf 65516601 65815605))) (.lf 86580988 86580988)) (.spT (.spC (.spT (.lf 60421533 60421533) (.lf 65452635 65719774)) (.spT (.lf 60360549 60360549) (.lf 65388748 65655887))) (.lf 86401801 86401801)))) (.spC (.spC (.spT (.spC (.spT (.lf 60301191 60301191) (.lf 65324999 65592136)) (.spT (.lf 60243447 60243447) (.lf 65293118 65528373))) (.lf 86231948 86231948)) (.spT (.spC (.spT (.lf 60187308 60187308) (.lf 65229402 65459737)) (.spT (.lf 60132764 60132764) (.lf 65165732 65396068))) (.lf 86071307 86071307))) (.spC (.spT (.spC (.spT (.lf 60079804 60079804) (.lf 65102016 65349130)) (.spT (.lf 60028419 60028419) (.lf 65070228 65285554))) (.lf 85919763 85919763)) (.spT (.spC (.spT (.lf 59978600 59978600) (.lf 65006745 65222132)) (.spT (.lf 59930339 59930339) (.lf 64975003 65190390))) (.lf 85777208 85777208)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59883627 59883627) (.lf 64920004 65113376)) (.spT (.lf 59838455 59838455) (.lf 64888320 65081693))) (.lf 85643541 85643541)) (.spT (.spC (.spT (.lf 59794817 59794817) (.lf 64825014 65003410)) (.spT (.lf 59752703 59752703) (.lf 64793361 64971757))) (.lf 85518670 85518670))) (.spC (.spT (.spC (.spT (.lf 59712107 59712107) (.lf 64730118 64918586)) (.spT (.lf 59673022 59673022) (.lf 64730118 64886979))) (.lf 85402505 85402505)) (.spT (.spC (.spT (.lf 59635440 59635440) (.lf 64666935 64818840)) (.spT (.lf 59599356 59599356) (.lf 64635360 64787264))) (.lf 85294967 85294967)))) (.spC (.spC (.spT (.spC (.spT (.lf 59564764 59564764) (.lf 64603815 64755801)) (.spT (.lf 59531656 59531656) (.lf 64572285 64724272))) (.lf 85195981 85195981)) (.spT (.spC (.spT (.lf 59500029 59500029) (.lf 64540725 64661244)) (.spT (.lf 59469875 59469875) (.lf 64509226 64629745))) (.lf 85105478 85105478))) (.spC (.spT (.spC (.spT (.lf 59441191 59441191) (.lf 64477758 64614780)) (.spT (.lf 59413970 59413970) (.lf 64446275 64551813))) (.lf 85023398 85023398)) (.spT (.spC (.spT (.lf 59388209 59388209) (.lf 64414823 64530363)) (.spT (.lf 59363903 59363903) (.lf 64383370 64498911))) (.lf 84949683 84949683))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59341048 59341048) (.lf 64383492 64494212)) (.spT (.lf 59319640 59319640) (.lf 64352055 64462774))) (.lf 84884284 84884284)) (.spT (.spC (.spT (.lf 59299676 59299676) (.lf 64352055 64431368)) (.spT (.lf 59281152 59281152) (.lf 64320648 64399961))) (.lf 84827156 84827156))) (.spC (.spT (.spC (.spT (.lf 59264064 59264064) (.lf 64320648 64394987)) (.spT (.lf 59248411 59248411) (.lf 64289242 64363581))) (.lf 84778261 84778261)) (.spT (.spC (.spT (.lf 59234189 59234189) (.lf 64289257 64332205)) (.spT (.lf 59221396 59221396) (.lf 64257866 64332205))) (.lf 84737565 84737565)))) (.spC (.spC (.spT (.spC (.spT (.lf 59210030 59210030) (.lf 64257912 64300910)) (.spT (.lf 59200088 59200088) (.lf 64257912 64300910))) (.lf 84705041 84705041)) (.spT (.spC (.spT (.lf 59191570 59191570) (.lf 64257912 64295941)) (.spT (.lf 59184474 59184474) (.lf 64226536 64264565))) (.lf 84680667 84680667))) (.spC (.spT (.spC (.spT (.lf 59178799 59178799) (.lf 64226536 64259596)) (.spT (.lf 59174543 59174543) (.lf 64226536 64259596))) (.lf 84664427 84664427)) (.spT (.spC (.spT (.lf 59171706 59171706) (.lf 64257912 64259596)) (.spT (.lf 59170288 59170288) (.lf 64226536 64228220))) (.lf 84656310 84656310)))))) = true) :=
  ⟨c4_B0b_sub_219, c4_B0b_sub_220⟩
