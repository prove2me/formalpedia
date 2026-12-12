-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P12_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:12:04.197242+00:00
-- url     : https://prove2.me/submissions/e84e14e9-27d7-4f0b-9e52-6ad01a759f37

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_207_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62513307 62513307) (.lf 67504851 68171031)) (.spT (.lf 62412610 62412610) (.lf 67406064 68039314))) (.lf 89366053 89366053)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62313881 62313881) (.lf 67307356 67930543)) (.spT (.lf 62217098 62217098) (.lf 67208810 67831996))) (.lf 89083539 89083539)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62122242 62122242) (.lf 67110854 67701562)) (.spT (.lf 62029295 62029295) (.lf 67012643 67603351))) (.lf 88812110 88812110)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61938239 61938239) (.lf 66914560 67495141)) (.spT (.lf 61849056 61849056) (.lf 66849214 67397121))) (.lf 88551554 88551554)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61761727 61761727) (.lf 66750585 67331828)) (.spT (.lf 61676238 61676238) (.lf 66652901 67201583))) (.lf 88301665 88301665)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61592571 61592571) (.lf 66587699 67098970)) (.spT (.lf 61510709 61510709) (.lf 66490254 67001525))) (.lf 88062252 88062252)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61430639 61430639) (.lf 66425384 66936723)) (.spT (.lf 61352343 61352343) (.lf 66328176 66839515))) (.lf 87833131 87833131)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61275809 61275809) (.lf 66263450 66737596)) (.spT (.lf 61201020 61201020) (.lf 66166479 66640625))) (.lf 87614127 87614127)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61127964 61127964) (.lf 66102366 66572103)) (.spT (.lf 61056626 61056626) (.lf 66037844 66475320))) (.lf 87405078 87405078)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60986994 60986994) (.lf 65973386 66411091)) (.spT (.lf 60919054 60919054) (.lf 65876792 66314497))) (.lf 87205826 87205826)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60852795 60852795) (.lf 65844657 66260488)) (.spT (.lf 60788204 60788204) (.lf 65748252 66164083))) (.lf 87016226 87016226)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60725268 60725268) (.lf 65684107 66111819)) (.spT (.lf 60663978 60663978) (.lf 65619963 66015602))) (.lf 86836137 86836137)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p12 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60604321 60604321) (.lf 65588451 65967706)) (.spT (.lf 60546287 60546287) (.lf 65524431 65903686))) (.lf 86665431 86665431)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p13 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60489866 60489866) (.lf 65460473 65819615)) (.spT (.lf 60435047 60435047) (.lf 65396578 65755720))) (.lf 86503982 86503982)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p14 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60381821 60381821) (.lf 65364771 65707237)) (.spT (.lf 60330178 60330178) (.lf 65300969 65643435))) (.lf 86351676 86351676)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_207_p15 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60280109 60280109) (.lf 65269068 65574693)) (.spT (.lf 60231605 60231605) (.lf 65205360 65510985))) (.lf 86208405 86208405)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_207 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62513307 62513307) (.lf 67504851 68171031)) (.spT (.lf 62412610 62412610) (.lf 67406064 68039314))) (.lf 89366053 89366053)) (.spT (.spC (.spT (.lf 62313881 62313881) (.lf 67307356 67930543)) (.spT (.lf 62217098 62217098) (.lf 67208810 67831996))) (.lf 89083539 89083539))) (.spC (.spT (.spC (.spT (.lf 62122242 62122242) (.lf 67110854 67701562)) (.spT (.lf 62029295 62029295) (.lf 67012643 67603351))) (.lf 88812110 88812110)) (.spT (.spC (.spT (.lf 61938239 61938239) (.lf 66914560 67495141)) (.spT (.lf 61849056 61849056) (.lf 66849214 67397121))) (.lf 88551554 88551554)))) (.spC (.spC (.spT (.spC (.spT (.lf 61761727 61761727) (.lf 66750585 67331828)) (.spT (.lf 61676238 61676238) (.lf 66652901 67201583))) (.lf 88301665 88301665)) (.spT (.spC (.spT (.lf 61592571 61592571) (.lf 66587699 67098970)) (.spT (.lf 61510709 61510709) (.lf 66490254 67001525))) (.lf 88062252 88062252))) (.spC (.spT (.spC (.spT (.lf 61430639 61430639) (.lf 66425384 66936723)) (.spT (.lf 61352343 61352343) (.lf 66328176 66839515))) (.lf 87833131 87833131)) (.spT (.spC (.spT (.lf 61275809 61275809) (.lf 66263450 66737596)) (.spT (.lf 61201020 61201020) (.lf 66166479 66640625))) (.lf 87614127 87614127))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 61127964 61127964) (.lf 66102366 66572103)) (.spT (.lf 61056626 61056626) (.lf 66037844 66475320))) (.lf 87405078 87405078)) (.spT (.spC (.spT (.lf 60986994 60986994) (.lf 65973386 66411091)) (.spT (.lf 60919054 60919054) (.lf 65876792 66314497))) (.lf 87205826 87205826))) (.spC (.spT (.spC (.spT (.lf 60852795 60852795) (.lf 65844657 66260488)) (.spT (.lf 60788204 60788204) (.lf 65748252 66164083))) (.lf 87016226 87016226)) (.spT (.spC (.spT (.lf 60725268 60725268) (.lf 65684107 66111819)) (.spT (.lf 60663978 60663978) (.lf 65619963 66015602))) (.lf 86836137 86836137)))) (.spC (.spC (.spT (.spC (.spT (.lf 60604321 60604321) (.lf 65588451 65967706)) (.spT (.lf 60546287 60546287) (.lf 65524431 65903686))) (.lf 86665431 86665431)) (.spT (.spC (.spT (.lf 60489866 60489866) (.lf 65460473 65819615)) (.spT (.lf 60435047 60435047) (.lf 65396578 65755720))) (.lf 86503982 86503982))) (.spC (.spT (.spC (.spT (.lf 60381821 60381821) (.lf 65364771 65707237)) (.spT (.lf 60330178 60330178) (.lf 65300969 65643435))) (.lf 86351676 86351676)) (.spT (.spC (.spT (.lf 60280109 60280109) (.lf 65269068 65574693)) (.spT (.lf 60231605 60231605) (.lf 65205360 65510985))) (.lf 86208405 86208405)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p0 c4_B0c_sub_207_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p2 c4_B0c_sub_207_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p4 c4_B0c_sub_207_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p6 c4_B0c_sub_207_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p8 c4_B0c_sub_207_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p10 c4_B0c_sub_207_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p12 c4_B0c_sub_207_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) c4_B0c_sub_207_p14 c4_B0c_sub_207_p15))))

private theorem c4_B0c_sub_208_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60184658 60184658) (.lf 65150466 65467736)) (.spT (.lf 60139260 60139260) (.lf 65118654 65404113))) (.lf 86074066 86074066)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60095401 60095401) (.lf 65086889 65355779)) (.spT (.lf 60053076 60053076) (.lf 65055124 65324014))) (.lf 85948567 85948567)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60012276 60012276) (.lf 64991562 65255471)) (.spT (.lf 59972994 59972994) (.lf 64991562 65223737))) (.lf 85831818 85831818)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59935224 59935224) (.lf 64928094 65160361)) (.spT (.lf 59898959 59898959) (.lf 64896406 65128674))) (.lf 85723739 85723739)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59864192 59864192) (.lf 64864935 65092125)) (.spT (.lf 59830919 59830919) (.lf 64833278 65028811))) (.lf 85624256 85624256)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59799132 59799132) (.lf 64801621 64997216)) (.spT (.lf 59768827 59768827) (.lf 64769995 64965590))) (.lf 85533298 85533298)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59739998 59739998) (.lf 64738400 64929055)) (.spT (.lf 59712641 59712641) (.lf 64738400 64897445))) (.lf 85450805 85450805)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59686750 59686750) (.lf 64706789 64860876)) (.spT (.lf 59662322 59662322) (.lf 64675210 64829297))) (.lf 85376720 85376720)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59639352 59639352) (.lf 64643891 64798101)) (.spT (.lf 59617837 59617837) (.lf 64643891 64766536))) (.lf 85310992 85310992)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59597772 59597772) (.lf 64612327 64729988)) (.spT (.lf 59579154 59579154) (.lf 64612327 64729988))) (.lf 85253577 85253577)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59561981 59561981) (.lf 64580793 64693458)) (.spT (.lf 59546249 59546249) (.lf 64580793 64661925))) (.lf 85204436 85204436)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59531955 59531955) (.lf 64549260 64630407)) (.spT (.lf 59519098 59519098) (.lf 64549260 64630407))) (.lf 85163536 85163536)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p12 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59507675 59507675) (.lf 64549306 64625461)) (.spT (.lf 59497684 59497684) (.lf 64549306 64593943))) (.lf 85130848 85130848)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p13 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59489123 59489123) (.lf 64549306 64588951)) (.spT (.lf 59481991 59481991) (.lf 64517788 64557433))) (.lf 85106352 85106352)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p14 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59476287 59476287) (.lf 64517788 64557433)) (.spT (.lf 59472010 59472010) (.lf 64517788 64557433))) (.lf 85090030 85090030)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_208_p15 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59469159 59469159) (.lf 64517788 64552442)) (.spT (.lf 59467734 59467734) (.lf 64549306 64552442))) (.lf 85081872 85081872)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_208 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60184658 60184658) (.lf 65150466 65467736)) (.spT (.lf 60139260 60139260) (.lf 65118654 65404113))) (.lf 86074066 86074066)) (.spT (.spC (.spT (.lf 60095401 60095401) (.lf 65086889 65355779)) (.spT (.lf 60053076 60053076) (.lf 65055124 65324014))) (.lf 85948567 85948567))) (.spC (.spT (.spC (.spT (.lf 60012276 60012276) (.lf 64991562 65255471)) (.spT (.lf 59972994 59972994) (.lf 64991562 65223737))) (.lf 85831818 85831818)) (.spT (.spC (.spT (.lf 59935224 59935224) (.lf 64928094 65160361)) (.spT (.lf 59898959 59898959) (.lf 64896406 65128674))) (.lf 85723739 85723739)))) (.spC (.spC (.spT (.spC (.spT (.lf 59864192 59864192) (.lf 64864935 65092125)) (.spT (.lf 59830919 59830919) (.lf 64833278 65028811))) (.lf 85624256 85624256)) (.spT (.spC (.spT (.lf 59799132 59799132) (.lf 64801621 64997216)) (.spT (.lf 59768827 59768827) (.lf 64769995 64965590))) (.lf 85533298 85533298))) (.spC (.spT (.spC (.spT (.lf 59739998 59739998) (.lf 64738400 64929055)) (.spT (.lf 59712641 59712641) (.lf 64738400 64897445))) (.lf 85450805 85450805)) (.spT (.spC (.spT (.lf 59686750 59686750) (.lf 64706789 64860876)) (.spT (.lf 59662322 59662322) (.lf 64675210 64829297))) (.lf 85376720 85376720))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59639352 59639352) (.lf 64643891 64798101)) (.spT (.lf 59617837 59617837) (.lf 64643891 64766536))) (.lf 85310992 85310992)) (.spT (.spC (.spT (.lf 59597772 59597772) (.lf 64612327 64729988)) (.spT (.lf 59579154 59579154) (.lf 64612327 64729988))) (.lf 85253577 85253577))) (.spC (.spT (.spC (.spT (.lf 59561981 59561981) (.lf 64580793 64693458)) (.spT (.lf 59546249 59546249) (.lf 64580793 64661925))) (.lf 85204436 85204436)) (.spT (.spC (.spT (.lf 59531955 59531955) (.lf 64549260 64630407)) (.spT (.lf 59519098 59519098) (.lf 64549260 64630407))) (.lf 85163536 85163536)))) (.spC (.spC (.spT (.spC (.spT (.lf 59507675 59507675) (.lf 64549306 64625461)) (.spT (.lf 59497684 59497684) (.lf 64549306 64593943))) (.lf 85130848 85130848)) (.spT (.spC (.spT (.lf 59489123 59489123) (.lf 64549306 64588951)) (.spT (.lf 59481991 59481991) (.lf 64517788 64557433))) (.lf 85106352 85106352))) (.spC (.spT (.spC (.spT (.lf 59476287 59476287) (.lf 64517788 64557433)) (.spT (.lf 59472010 59472010) (.lf 64517788 64557433))) (.lf 85090030 85090030)) (.spT (.spC (.spT (.lf 59469159 59469159) (.lf 64517788 64552442)) (.spT (.lf 59467734 59467734) (.lf 64549306 64552442))) (.lf 85081872 85081872)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p0 c4_B0c_sub_208_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p2 c4_B0c_sub_208_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p4 c4_B0c_sub_208_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p6 c4_B0c_sub_208_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p8 c4_B0c_sub_208_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p10 c4_B0c_sub_208_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p12 c4_B0c_sub_208_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) c4_B0c_sub_208_p14 c4_B0c_sub_208_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62513307 62513307) (.lf 67504851 68171031)) (.spT (.lf 62412610 62412610) (.lf 67406064 68039314))) (.lf 89366053 89366053)) (.spT (.spC (.spT (.lf 62313881 62313881) (.lf 67307356 67930543)) (.spT (.lf 62217098 62217098) (.lf 67208810 67831996))) (.lf 89083539 89083539))) (.spC (.spT (.spC (.spT (.lf 62122242 62122242) (.lf 67110854 67701562)) (.spT (.lf 62029295 62029295) (.lf 67012643 67603351))) (.lf 88812110 88812110)) (.spT (.spC (.spT (.lf 61938239 61938239) (.lf 66914560 67495141)) (.spT (.lf 61849056 61849056) (.lf 66849214 67397121))) (.lf 88551554 88551554)))) (.spC (.spC (.spT (.spC (.spT (.lf 61761727 61761727) (.lf 66750585 67331828)) (.spT (.lf 61676238 61676238) (.lf 66652901 67201583))) (.lf 88301665 88301665)) (.spT (.spC (.spT (.lf 61592571 61592571) (.lf 66587699 67098970)) (.spT (.lf 61510709 61510709) (.lf 66490254 67001525))) (.lf 88062252 88062252))) (.spC (.spT (.spC (.spT (.lf 61430639 61430639) (.lf 66425384 66936723)) (.spT (.lf 61352343 61352343) (.lf 66328176 66839515))) (.lf 87833131 87833131)) (.spT (.spC (.spT (.lf 61275809 61275809) (.lf 66263450 66737596)) (.spT (.lf 61201020 61201020) (.lf 66166479 66640625))) (.lf 87614127 87614127))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 61127964 61127964) (.lf 66102366 66572103)) (.spT (.lf 61056626 61056626) (.lf 66037844 66475320))) (.lf 87405078 87405078)) (.spT (.spC (.spT (.lf 60986994 60986994) (.lf 65973386 66411091)) (.spT (.lf 60919054 60919054) (.lf 65876792 66314497))) (.lf 87205826 87205826))) (.spC (.spT (.spC (.spT (.lf 60852795 60852795) (.lf 65844657 66260488)) (.spT (.lf 60788204 60788204) (.lf 65748252 66164083))) (.lf 87016226 87016226)) (.spT (.spC (.spT (.lf 60725268 60725268) (.lf 65684107 66111819)) (.spT (.lf 60663978 60663978) (.lf 65619963 66015602))) (.lf 86836137 86836137)))) (.spC (.spC (.spT (.spC (.spT (.lf 60604321 60604321) (.lf 65588451 65967706)) (.spT (.lf 60546287 60546287) (.lf 65524431 65903686))) (.lf 86665431 86665431)) (.spT (.spC (.spT (.lf 60489866 60489866) (.lf 65460473 65819615)) (.spT (.lf 60435047 60435047) (.lf 65396578 65755720))) (.lf 86503982 86503982))) (.spC (.spT (.spC (.spT (.lf 60381821 60381821) (.lf 65364771 65707237)) (.spT (.lf 60330178 60330178) (.lf 65300969 65643435))) (.lf 86351676 86351676)) (.spT (.spC (.spT (.lf 60280109 60280109) (.lf 65269068 65574693)) (.spT (.lf 60231605 60231605) (.lf 65205360 65510985))) (.lf 86208405 86208405)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60184658 60184658) (.lf 65150466 65467736)) (.spT (.lf 60139260 60139260) (.lf 65118654 65404113))) (.lf 86074066 86074066)) (.spT (.spC (.spT (.lf 60095401 60095401) (.lf 65086889 65355779)) (.spT (.lf 60053076 60053076) (.lf 65055124 65324014))) (.lf 85948567 85948567))) (.spC (.spT (.spC (.spT (.lf 60012276 60012276) (.lf 64991562 65255471)) (.spT (.lf 59972994 59972994) (.lf 64991562 65223737))) (.lf 85831818 85831818)) (.spT (.spC (.spT (.lf 59935224 59935224) (.lf 64928094 65160361)) (.spT (.lf 59898959 59898959) (.lf 64896406 65128674))) (.lf 85723739 85723739)))) (.spC (.spC (.spT (.spC (.spT (.lf 59864192 59864192) (.lf 64864935 65092125)) (.spT (.lf 59830919 59830919) (.lf 64833278 65028811))) (.lf 85624256 85624256)) (.spT (.spC (.spT (.lf 59799132 59799132) (.lf 64801621 64997216)) (.spT (.lf 59768827 59768827) (.lf 64769995 64965590))) (.lf 85533298 85533298))) (.spC (.spT (.spC (.spT (.lf 59739998 59739998) (.lf 64738400 64929055)) (.spT (.lf 59712641 59712641) (.lf 64738400 64897445))) (.lf 85450805 85450805)) (.spT (.spC (.spT (.lf 59686750 59686750) (.lf 64706789 64860876)) (.spT (.lf 59662322 59662322) (.lf 64675210 64829297))) (.lf 85376720 85376720))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59639352 59639352) (.lf 64643891 64798101)) (.spT (.lf 59617837 59617837) (.lf 64643891 64766536))) (.lf 85310992 85310992)) (.spT (.spC (.spT (.lf 59597772 59597772) (.lf 64612327 64729988)) (.spT (.lf 59579154 59579154) (.lf 64612327 64729988))) (.lf 85253577 85253577))) (.spC (.spT (.spC (.spT (.lf 59561981 59561981) (.lf 64580793 64693458)) (.spT (.lf 59546249 59546249) (.lf 64580793 64661925))) (.lf 85204436 85204436)) (.spT (.spC (.spT (.lf 59531955 59531955) (.lf 64549260 64630407)) (.spT (.lf 59519098 59519098) (.lf 64549260 64630407))) (.lf 85163536 85163536)))) (.spC (.spC (.spT (.spC (.spT (.lf 59507675 59507675) (.lf 64549306 64625461)) (.spT (.lf 59497684 59497684) (.lf 64549306 64593943))) (.lf 85130848 85130848)) (.spT (.spC (.spT (.lf 59489123 59489123) (.lf 64549306 64588951)) (.spT (.lf 59481991 59481991) (.lf 64517788 64557433))) (.lf 85106352 85106352))) (.spC (.spT (.spC (.spT (.lf 59476287 59476287) (.lf 64517788 64557433)) (.spT (.lf 59472010 59472010) (.lf 64517788 64557433))) (.lf 85090030 85090030)) (.spT (.spC (.spT (.lf 59469159 59469159) (.lf 64517788 64552442)) (.spT (.lf 59467734 59467734) (.lf 64549306 64552442))) (.lf 85081872 85081872)))))) = true) :=
  ⟨c4_B0c_sub_207, c4_B0c_sub_208⟩
