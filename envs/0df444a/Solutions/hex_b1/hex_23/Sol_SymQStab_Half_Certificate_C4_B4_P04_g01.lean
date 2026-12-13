-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:20.102547+00:00
-- url     : https://prove2.me/submissions/b04e3166-45b3-4306-a028-0ad756efbc5b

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

private theorem c4_B4_sub_87_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 214888949 253106723) (.lf 214888949 253106723)) (.lf 294228734 348115494)) (.spT (.spC (.lf 218273027 254495213) (.lf 218273027 254495213)) (.lf 298609627 349989662))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_87_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 221918548 255603405) (.lf 221918548 255603405)) (.lf 304110603 352179069)) (.spT (.spC (.lf 224751247 257117785) (.lf 225854050 257338346)) (.lf 309503698 355626682))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_87 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 214888949 253106723) (.lf 214888949 253106723)) (.lf 294228734 348115494)) (.spT (.spC (.lf 218273027 254495213) (.lf 218273027 254495213)) (.lf 298609627 349989662))) (.spC (.spT (.spC (.lf 221918548 255603405) (.lf 221918548 255603405)) (.lf 304110603 352179069)) (.spT (.spC (.lf 224751247 257117785) (.lf 225854050 257338346)) (.lf 309503698 355626682)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B4_sub_87_p0 c4_B4_sub_87_p1)

private theorem c4_B4_sub_88_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 372678840 444115704) (.lf 411231824 490700559)) (.spT (.lf 378926908 446173574) (.lf 418126243 493539438))) (.spC (.lf 569097500 682512613) (.lf 569097500 682512613))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_88_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 385724936 449088425) (.lf 425627515 497304042)) (.spT (.lf 392470278 452747470) (.lf 434006010 501912214))) (.lf 590594224 692937989)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_88 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 372678840 444115704) (.lf 411231824 490700559)) (.spT (.lf 378926908 446173574) (.lf 418126243 493539438))) (.spC (.lf 569097500 682512613) (.lf 569097500 682512613))) (.spT (.spC (.spT (.lf 385724936 449088425) (.lf 425627515 497304042)) (.spT (.lf 392470278 452747470) (.lf 434006010 501912214))) (.lf 590594224 692937989))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B4_sub_88_p0 c4_B4_sub_88_p1)

theorem c4_B4_sub_89 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 718794326 872353333) (.lf 793152360 968399126)) (.spT (.lf 745999689 884601301) (.lf 823172071 979459020))) (.spC (.lf 1095999765 1347508101) (.lf 1095999765 1347508101))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_90 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1369674224 1712682130) (.lf 1369674224 1712682130)) (.lf 1627219804 2066807303)) (.spT (.lf 1860766819 2410848822) (.lf 2076062154 2733791824))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_92_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18596450 18596450) (.lf 19734064 22163200)) (.spT (.lf 18567526 18567526) (.lf 19724415 22134250))) (.lf 30578594 34374608)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18538895 18538895) (.lf 19693478 22095622)) (.spT (.lf 18510553 18510553) (.lf 19674283 22076428))) (.lf 30563663 34322470)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p2 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18482498 18482498) (.lf 19655079 22040229)) (.spT (.lf 18454726 18454726) (.lf 19645492 22001878))) (.lf 30632010 34353322)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p3 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18427236 18427236) (.lf 19626321 21974988)) (.spT (.lf 18400023 18400023) (.lf 19616737 21946238))) (.lf 30617060 34301237)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p4 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18373086 18373086) (.lf 19597608 21922393)) (.spT (.lf 18346421 18346421) (.lf 19578461 21884098))) (.lf 30587204 34246197)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p5 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18320027 18320027) (.lf 19568906 21857261)) (.spT (.lf 18293900 18293900) (.lf 19540198 21828554))) (.lf 30572276 34194188)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p6 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18268038 18268038) (.lf 19530676 21804715)) (.spT (.lf 18242438 18242438) (.lf 19521116 21766475))) (.lf 30591367 34188100)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p7 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18217098 18217098) (.lf 19500930 21741156)) (.spT (.lf 18192016 18192016) (.lf 19491399 21722094))) (.lf 30576430 34148355)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p8 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18167188 18167188) (.lf 19471028 21693706)) (.spT (.lf 18142613 18142613) (.lf 19461526 21665198))) (.lf 30610340 34145153)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p9 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18118289 18118289) (.lf 19442530 21631578)) (.spT (.lf 18094212 18094212) (.lf 19433032 21612582))) (.lf 30595400 34105443)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p10 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18070381 18070381) (.lf 19423547 21585768)) (.spT (.lf 18046793 18046793) (.lf 19404561 21566781))) (.lf 30580469 34053545)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p11 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18023447 18023447) (.lf 19393679 21533139)) (.spT (.lf 18000340 18000340) (.lf 19374749 21504745))) (.lf 30614363 34013854)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p12 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17977469 17977469) (.lf 19365303 21480702)) (.spT (.lf 17954834 17954834) (.lf 19346382 21452321))) (.lf 30599437 33974252)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p13 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16465299 18260830) (.lf 19335397 21433043)) (.spT (.lf 16457263 18234068) (.lf 19325960 21404734))) (.lf 30599437 33937650)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p14 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16449219 18211496) (.lf 19316514 21380612)) (.spT (.lf 16441187 18194180) (.lf 19307082 21361748))) (.lf 30633260 33946750)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_92_p15 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16425136 18165396) (.lf 19288233 21329871)) (.spT (.lf 16425136 18155969) (.lf 19288233 21320444))) (.lf 30618310 33858357)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_92 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18596450 18596450) (.lf 19734064 22163200)) (.spT (.lf 18567526 18567526) (.lf 19724415 22134250))) (.lf 30578594 34374608)) (.spT (.spC (.spT (.lf 18538895 18538895) (.lf 19693478 22095622)) (.spT (.lf 18510553 18510553) (.lf 19674283 22076428))) (.lf 30563663 34322470))) (.spC (.spT (.spC (.spT (.lf 18482498 18482498) (.lf 19655079 22040229)) (.spT (.lf 18454726 18454726) (.lf 19645492 22001878))) (.lf 30632010 34353322)) (.spT (.spC (.spT (.lf 18427236 18427236) (.lf 19626321 21974988)) (.spT (.lf 18400023 18400023) (.lf 19616737 21946238))) (.lf 30617060 34301237)))) (.spC (.spC (.spT (.spC (.spT (.lf 18373086 18373086) (.lf 19597608 21922393)) (.spT (.lf 18346421 18346421) (.lf 19578461 21884098))) (.lf 30587204 34246197)) (.spT (.spC (.spT (.lf 18320027 18320027) (.lf 19568906 21857261)) (.spT (.lf 18293900 18293900) (.lf 19540198 21828554))) (.lf 30572276 34194188))) (.spC (.spT (.spC (.spT (.lf 18268038 18268038) (.lf 19530676 21804715)) (.spT (.lf 18242438 18242438) (.lf 19521116 21766475))) (.lf 30591367 34188100)) (.spT (.spC (.spT (.lf 18217098 18217098) (.lf 19500930 21741156)) (.spT (.lf 18192016 18192016) (.lf 19491399 21722094))) (.lf 30576430 34148355))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18167188 18167188) (.lf 19471028 21693706)) (.spT (.lf 18142613 18142613) (.lf 19461526 21665198))) (.lf 30610340 34145153)) (.spT (.spC (.spT (.lf 18118289 18118289) (.lf 19442530 21631578)) (.spT (.lf 18094212 18094212) (.lf 19433032 21612582))) (.lf 30595400 34105443))) (.spC (.spT (.spC (.spT (.lf 18070381 18070381) (.lf 19423547 21585768)) (.spT (.lf 18046793 18046793) (.lf 19404561 21566781))) (.lf 30580469 34053545)) (.spT (.spC (.spT (.lf 18023447 18023447) (.lf 19393679 21533139)) (.spT (.lf 18000340 18000340) (.lf 19374749 21504745))) (.lf 30614363 34013854)))) (.spC (.spC (.spT (.spC (.spT (.lf 17977469 17977469) (.lf 19365303 21480702)) (.spT (.lf 17954834 17954834) (.lf 19346382 21452321))) (.lf 30599437 33974252)) (.spT (.spC (.spT (.lf 16465299 18260830) (.lf 19335397 21433043)) (.spT (.lf 16457263 18234068) (.lf 19325960 21404734))) (.lf 30599437 33937650))) (.spC (.spT (.spC (.spT (.lf 16449219 18211496) (.lf 19316514 21380612)) (.spT (.lf 16441187 18194180) (.lf 19307082 21361748))) (.lf 30633260 33946750)) (.spT (.spC (.spT (.lf 16425136 18165396) (.lf 19288233 21329871)) (.spT (.lf 16425136 18155969) (.lf 19288233 21320444))) (.lf 30618310 33858357)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p0 c4_B4_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p2 c4_B4_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p4 c4_B4_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p6 c4_B4_sub_92_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p8 c4_B4_sub_92_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p10 c4_B4_sub_92_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p12 c4_B4_sub_92_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B4_sub_92_p14 c4_B4_sub_92_p15))))

private theorem c4_B4_sub_93_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16406271 18120188) (.lf 19266079 21281029)) (.spT (.lf 16390296 18104506) (.lf 19247320 21262269))) (.lf 30618667 33822516)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16385215 18090961) (.lf 19241353 21247745)) (.spT (.lf 16385215 18062692) (.lf 19241353 21219477))) (.lf 30603724 33880386)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p2 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16366330 18048514) (.lf 19219176 21201660)) (.spT (.lf 16358346 18021927) (.lf 19209801 21173535))) (.lf 30603724 33843866)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p3 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16358346 18006936) (.lf 19209801 21158544)) (.spT (.lf 16342379 17981887) (.lf 19191050 21130418))) (.lf 30701188 33819500)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p4 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16334403 17968740) (.lf 19181684 21115735)) (.spT (.lf 16326423 17942166) (.lf 19172314 21087623))) (.lf 30686205 33779883)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p5 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16326423 17927182) (.lf 19172314 21072640)) (.spT (.lf 16318444 17909978) (.lf 19162943 21053899))) (.lf 30686205 33755529)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p6 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16302484 17888699) (.lf 19144202 21029545)) (.spT (.lf 16310464 17868420) (.lf 19153572 21010803))) (.lf 30686205 33731175)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p7 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16291183 17850349) (.lf 19130931 20989018)) (.spT (.lf 16283244 17833233) (.lf 19121608 20970372))) (.lf 30783621 33792060)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p8 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16275301 17810434) (.lf 19112280 20946043)) (.spT (.lf 16192741 17728020) (.lf 19102957 20936720))) (.lf 30783614 33767728)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p9 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16184838 17705232) (.lf 19093634 20912366)) (.spT (.lf 16110254 17686586) (.lf 19093634 20893719))) (.lf 30783614 33743374)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p10 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16102380 17669998) (.lf 19084302 20875564)) (.spT (.lf 16094509 17652909) (.lf 19074974 20856909))) (.lf 30798645 33722166)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p11 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16086639 17639438) (.lf 19065646 20841870)) (.spT (.lf 16086639 17620782) (.lf 19065646 20823215))) (.lf 30798645 33697800)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p12 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16070899 17608877) (.lf 19046991 20808177)) (.spT (.lf 16070899 17590222) (.lf 19046991 20789522))) (.lf 30798645 33673433)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p13 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16059382 17502928) (.lf 19033342 20774284)) (.spT (.lf 16059382 17484359) (.lf 19033342 20755715))) (.lf 30813683 33664391)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p14 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16059386 17478542) (.lf 19033347 20749898)) (.spT (.lf 16059386 17459973) (.lf 19033347 20731329))) (.lf 30911202 33640009)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_93_p15 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16051552 17441551) (.lf 19024062 20711311)) (.spT (.lf 16035877 17426166) (.lf 19005484 20692733))) (.lf 30926296 33630963)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_93 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16406271 18120188) (.lf 19266079 21281029)) (.spT (.lf 16390296 18104506) (.lf 19247320 21262269))) (.lf 30618667 33822516)) (.spT (.spC (.spT (.lf 16385215 18090961) (.lf 19241353 21247745)) (.spT (.lf 16385215 18062692) (.lf 19241353 21219477))) (.lf 30603724 33880386))) (.spC (.spT (.spC (.spT (.lf 16366330 18048514) (.lf 19219176 21201660)) (.spT (.lf 16358346 18021927) (.lf 19209801 21173535))) (.lf 30603724 33843866)) (.spT (.spC (.spT (.lf 16358346 18006936) (.lf 19209801 21158544)) (.spT (.lf 16342379 17981887) (.lf 19191050 21130418))) (.lf 30701188 33819500)))) (.spC (.spC (.spT (.spC (.spT (.lf 16334403 17968740) (.lf 19181684 21115735)) (.spT (.lf 16326423 17942166) (.lf 19172314 21087623))) (.lf 30686205 33779883)) (.spT (.spC (.spT (.lf 16326423 17927182) (.lf 19172314 21072640)) (.spT (.lf 16318444 17909978) (.lf 19162943 21053899))) (.lf 30686205 33755529))) (.spC (.spT (.spC (.spT (.lf 16302484 17888699) (.lf 19144202 21029545)) (.spT (.lf 16310464 17868420) (.lf 19153572 21010803))) (.lf 30686205 33731175)) (.spT (.spC (.spT (.lf 16291183 17850349) (.lf 19130931 20989018)) (.spT (.lf 16283244 17833233) (.lf 19121608 20970372))) (.lf 30783621 33792060))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16275301 17810434) (.lf 19112280 20946043)) (.spT (.lf 16192741 17728020) (.lf 19102957 20936720))) (.lf 30783614 33767728)) (.spT (.spC (.spT (.lf 16184838 17705232) (.lf 19093634 20912366)) (.spT (.lf 16110254 17686586) (.lf 19093634 20893719))) (.lf 30783614 33743374))) (.spC (.spT (.spC (.spT (.lf 16102380 17669998) (.lf 19084302 20875564)) (.spT (.lf 16094509 17652909) (.lf 19074974 20856909))) (.lf 30798645 33722166)) (.spT (.spC (.spT (.lf 16086639 17639438) (.lf 19065646 20841870)) (.spT (.lf 16086639 17620782) (.lf 19065646 20823215))) (.lf 30798645 33697800)))) (.spC (.spC (.spT (.spC (.spT (.lf 16070899 17608877) (.lf 19046991 20808177)) (.spT (.lf 16070899 17590222) (.lf 19046991 20789522))) (.lf 30798645 33673433)) (.spT (.spC (.spT (.lf 16059382 17502928) (.lf 19033342 20774284)) (.spT (.lf 16059382 17484359) (.lf 19033342 20755715))) (.lf 30813683 33664391))) (.spC (.spT (.spC (.spT (.lf 16059386 17478542) (.lf 19033347 20749898)) (.spT (.lf 16059386 17459973) (.lf 19033347 20731329))) (.lf 30911202 33640009)) (.spT (.spC (.spT (.lf 16051552 17441551) (.lf 19024062 20711311)) (.spT (.lf 16035877 17426166) (.lf 19005484 20692733))) (.lf 30926296 33630963)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p0 c4_B4_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p2 c4_B4_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p4 c4_B4_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p6 c4_B4_sub_93_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p8 c4_B4_sub_93_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p10 c4_B4_sub_93_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p12 c4_B4_sub_93_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B4_sub_93_p14 c4_B4_sub_93_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 214888949 253106723) (.lf 214888949 253106723)) (.lf 294228734 348115494)) (.spT (.spC (.lf 218273027 254495213) (.lf 218273027 254495213)) (.lf 298609627 349989662))) (.spC (.spT (.spC (.lf 221918548 255603405) (.lf 221918548 255603405)) (.lf 304110603 352179069)) (.spT (.spC (.lf 224751247 257117785) (.lf 225854050 257338346)) (.lf 309503698 355626682)))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 372678840 444115704) (.lf 411231824 490700559)) (.spT (.lf 378926908 446173574) (.lf 418126243 493539438))) (.spC (.lf 569097500 682512613) (.lf 569097500 682512613))) (.spT (.spC (.spT (.lf 385724936 449088425) (.lf 425627515 497304042)) (.spT (.lf 392470278 452747470) (.lf 434006010 501912214))) (.lf 590594224 692937989))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 718794326 872353333) (.lf 793152360 968399126)) (.spT (.lf 745999689 884601301) (.lf 823172071 979459020))) (.spC (.lf 1095999765 1347508101) (.lf 1095999765 1347508101))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1369674224 1712682130) (.lf 1369674224 1712682130)) (.lf 1627219804 2066807303)) (.spT (.lf 1860766819 2410848822) (.lf 2076062154 2733791824))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18596450 18596450) (.lf 19734064 22163200)) (.spT (.lf 18567526 18567526) (.lf 19724415 22134250))) (.lf 30578594 34374608)) (.spT (.spC (.spT (.lf 18538895 18538895) (.lf 19693478 22095622)) (.spT (.lf 18510553 18510553) (.lf 19674283 22076428))) (.lf 30563663 34322470))) (.spC (.spT (.spC (.spT (.lf 18482498 18482498) (.lf 19655079 22040229)) (.spT (.lf 18454726 18454726) (.lf 19645492 22001878))) (.lf 30632010 34353322)) (.spT (.spC (.spT (.lf 18427236 18427236) (.lf 19626321 21974988)) (.spT (.lf 18400023 18400023) (.lf 19616737 21946238))) (.lf 30617060 34301237)))) (.spC (.spC (.spT (.spC (.spT (.lf 18373086 18373086) (.lf 19597608 21922393)) (.spT (.lf 18346421 18346421) (.lf 19578461 21884098))) (.lf 30587204 34246197)) (.spT (.spC (.spT (.lf 18320027 18320027) (.lf 19568906 21857261)) (.spT (.lf 18293900 18293900) (.lf 19540198 21828554))) (.lf 30572276 34194188))) (.spC (.spT (.spC (.spT (.lf 18268038 18268038) (.lf 19530676 21804715)) (.spT (.lf 18242438 18242438) (.lf 19521116 21766475))) (.lf 30591367 34188100)) (.spT (.spC (.spT (.lf 18217098 18217098) (.lf 19500930 21741156)) (.spT (.lf 18192016 18192016) (.lf 19491399 21722094))) (.lf 30576430 34148355))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18167188 18167188) (.lf 19471028 21693706)) (.spT (.lf 18142613 18142613) (.lf 19461526 21665198))) (.lf 30610340 34145153)) (.spT (.spC (.spT (.lf 18118289 18118289) (.lf 19442530 21631578)) (.spT (.lf 18094212 18094212) (.lf 19433032 21612582))) (.lf 30595400 34105443))) (.spC (.spT (.spC (.spT (.lf 18070381 18070381) (.lf 19423547 21585768)) (.spT (.lf 18046793 18046793) (.lf 19404561 21566781))) (.lf 30580469 34053545)) (.spT (.spC (.spT (.lf 18023447 18023447) (.lf 19393679 21533139)) (.spT (.lf 18000340 18000340) (.lf 19374749 21504745))) (.lf 30614363 34013854)))) (.spC (.spC (.spT (.spC (.spT (.lf 17977469 17977469) (.lf 19365303 21480702)) (.spT (.lf 17954834 17954834) (.lf 19346382 21452321))) (.lf 30599437 33974252)) (.spT (.spC (.spT (.lf 16465299 18260830) (.lf 19335397 21433043)) (.spT (.lf 16457263 18234068) (.lf 19325960 21404734))) (.lf 30599437 33937650))) (.spC (.spT (.spC (.spT (.lf 16449219 18211496) (.lf 19316514 21380612)) (.spT (.lf 16441187 18194180) (.lf 19307082 21361748))) (.lf 30633260 33946750)) (.spT (.spC (.spT (.lf 16425136 18165396) (.lf 19288233 21329871)) (.spT (.lf 16425136 18155969) (.lf 19288233 21320444))) (.lf 30618310 33858357)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16406271 18120188) (.lf 19266079 21281029)) (.spT (.lf 16390296 18104506) (.lf 19247320 21262269))) (.lf 30618667 33822516)) (.spT (.spC (.spT (.lf 16385215 18090961) (.lf 19241353 21247745)) (.spT (.lf 16385215 18062692) (.lf 19241353 21219477))) (.lf 30603724 33880386))) (.spC (.spT (.spC (.spT (.lf 16366330 18048514) (.lf 19219176 21201660)) (.spT (.lf 16358346 18021927) (.lf 19209801 21173535))) (.lf 30603724 33843866)) (.spT (.spC (.spT (.lf 16358346 18006936) (.lf 19209801 21158544)) (.spT (.lf 16342379 17981887) (.lf 19191050 21130418))) (.lf 30701188 33819500)))) (.spC (.spC (.spT (.spC (.spT (.lf 16334403 17968740) (.lf 19181684 21115735)) (.spT (.lf 16326423 17942166) (.lf 19172314 21087623))) (.lf 30686205 33779883)) (.spT (.spC (.spT (.lf 16326423 17927182) (.lf 19172314 21072640)) (.spT (.lf 16318444 17909978) (.lf 19162943 21053899))) (.lf 30686205 33755529))) (.spC (.spT (.spC (.spT (.lf 16302484 17888699) (.lf 19144202 21029545)) (.spT (.lf 16310464 17868420) (.lf 19153572 21010803))) (.lf 30686205 33731175)) (.spT (.spC (.spT (.lf 16291183 17850349) (.lf 19130931 20989018)) (.spT (.lf 16283244 17833233) (.lf 19121608 20970372))) (.lf 30783621 33792060))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16275301 17810434) (.lf 19112280 20946043)) (.spT (.lf 16192741 17728020) (.lf 19102957 20936720))) (.lf 30783614 33767728)) (.spT (.spC (.spT (.lf 16184838 17705232) (.lf 19093634 20912366)) (.spT (.lf 16110254 17686586) (.lf 19093634 20893719))) (.lf 30783614 33743374))) (.spC (.spT (.spC (.spT (.lf 16102380 17669998) (.lf 19084302 20875564)) (.spT (.lf 16094509 17652909) (.lf 19074974 20856909))) (.lf 30798645 33722166)) (.spT (.spC (.spT (.lf 16086639 17639438) (.lf 19065646 20841870)) (.spT (.lf 16086639 17620782) (.lf 19065646 20823215))) (.lf 30798645 33697800)))) (.spC (.spC (.spT (.spC (.spT (.lf 16070899 17608877) (.lf 19046991 20808177)) (.spT (.lf 16070899 17590222) (.lf 19046991 20789522))) (.lf 30798645 33673433)) (.spT (.spC (.spT (.lf 16059382 17502928) (.lf 19033342 20774284)) (.spT (.lf 16059382 17484359) (.lf 19033342 20755715))) (.lf 30813683 33664391))) (.spC (.spT (.spC (.spT (.lf 16059386 17478542) (.lf 19033347 20749898)) (.spT (.lf 16059386 17459973) (.lf 19033347 20731329))) (.lf 30911202 33640009)) (.spT (.spC (.spT (.lf 16051552 17441551) (.lf 19024062 20711311)) (.spT (.lf 16035877 17426166) (.lf 19005484 20692733))) (.lf 30926296 33630963)))))) = true) :=
  ⟨c4_B4_sub_87, c4_B4_sub_88, c4_B4_sub_89, c4_B4_sub_90, c4_B4_bot_s1_3, c4_B4_sub_92, c4_B4_sub_93⟩
