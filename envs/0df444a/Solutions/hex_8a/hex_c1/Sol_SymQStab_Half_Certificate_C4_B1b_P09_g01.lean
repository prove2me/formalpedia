-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P09_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:31.610015+00:00
-- url     : https://prove2.me/submissions/90871c63-0be1-4a77-81b2-bfcdb24e6854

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_172_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211671933 211671933) (.lf 228625811 235010240)) (.spT (.lf 210383943 210383943) (.lf 227511650 233338999))) (.lf 320324356 320324356)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209198168 209198168) (.lf 226401824 231855667)) (.spT (.lf 208110938 208110938) (.lf 225519166 230531680))) (.lf 316722908 316722908)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207118955 207118955) (.lf 224649953 229070810)) (.spT (.lf 206219263 206219263) (.lf 223773270 227974957))) (.lf 313710092 313710092)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205409226 205409226) (.lf 223118745 226946043)) (.spT (.lf 204686507 204686507) (.lf 222574553 225857658))) (.lf 311249905 311249905)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204049047 204049047) (.lf 222048040 224963011)) (.spT (.lf 203495055 203495055) (.lf 221614353 224095636))) (.lf 309313875 309313875)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203022987 203022987) (.lf 221317699 223476854)) (.spT (.lf 202631544 202631544) (.lf 221101989 222829726))) (.lf 307880169 307880169)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202319655 202319655) (.lf 220994451 222258819)) (.spT (.lf 202086472 202086472) (.lf 220886701 221935571))) (.lf 306932940 306932940)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_172_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201931364 201931364) (.lf 220886754 221450428)) (.spT (.lf 201853915 201853915) (.lf 220994556 221234823))) (.lf 306461870 306461870)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_172 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 211671933 211671933) (.lf 228625811 235010240)) (.spT (.lf 210383943 210383943) (.lf 227511650 233338999))) (.lf 320324356 320324356)) (.spT (.spC (.spT (.lf 209198168 209198168) (.lf 226401824 231855667)) (.spT (.lf 208110938 208110938) (.lf 225519166 230531680))) (.lf 316722908 316722908))) (.spC (.spT (.spC (.spT (.lf 207118955 207118955) (.lf 224649953 229070810)) (.spT (.lf 206219263 206219263) (.lf 223773270 227974957))) (.lf 313710092 313710092)) (.spT (.spC (.spT (.lf 205409226 205409226) (.lf 223118745 226946043)) (.spT (.lf 204686507 204686507) (.lf 222574553 225857658))) (.lf 311249905 311249905)))) (.spC (.spC (.spT (.spC (.spT (.lf 204049047 204049047) (.lf 222048040 224963011)) (.spT (.lf 203495055 203495055) (.lf 221614353 224095636))) (.lf 309313875 309313875)) (.spT (.spC (.spT (.lf 203022987 203022987) (.lf 221317699 223476854)) (.spT (.lf 202631544 202631544) (.lf 221101989 222829726))) (.lf 307880169 307880169))) (.spC (.spT (.spC (.spT (.lf 202319655 202319655) (.lf 220994451 222258819)) (.spT (.lf 202086472 202086472) (.lf 220886701 221935571))) (.lf 306932940 306932940)) (.spT (.spC (.spT (.lf 201931364 201931364) (.lf 220886754 221450428)) (.spT (.lf 201853915 201853915) (.lf 220994556 221234823))) (.lf 306461870 306461870))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B1b_sub_172_p0 c4_B1b_sub_172_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B1b_sub_172_p2 c4_B1b_sub_172_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B1b_sub_172_p4 c4_B1b_sub_172_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B1b_sub_172_p6 c4_B1b_sub_172_p7)))

private theorem c4_B1b_sub_173_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 396158407 409761199) (.lf 439032693 453492971)) (.spT (.lf 393161369 404218344) (.lf 434770240 447525536))) (.lf 600914723 622642979)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_173_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 391055172 399911202) (.lf 431509155 442050768)) (.spT (.lf 388953752 395921633) (.lf 429190347 437834752))) (.lf 593614940 608255456)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_173_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 386723878 391922947) (.lf 427651458 433685784)) (.spT (.lf 385593106 389335767) (.lf 426401016 430976491))) (.lf 589604165 598775261)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_173_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 385216918 387940473) (.lf 425985015 428708571)) (.spT (.lf 385593106 386444657) (.lf 426401016 427252567))) (.lf 588453718 591177274)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_173 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 396158407 409761199) (.lf 439032693 453492971)) (.spT (.lf 393161369 404218344) (.lf 434770240 447525536))) (.lf 600914723 622642979)) (.spT (.spC (.spT (.lf 391055172 399911202) (.lf 431509155 442050768)) (.spT (.lf 388953752 395921633) (.lf 429190347 437834752))) (.lf 593614940 608255456))) (.spC (.spT (.spC (.spT (.lf 386723878 391922947) (.lf 427651458 433685784)) (.spT (.lf 385593106 389335767) (.lf 426401016 430976491))) (.lf 589604165 598775261)) (.spT (.spC (.spT (.lf 385216918 387940473) (.lf 425985015 428708571)) (.spT (.lf 385593106 386444657) (.lf 426401016 427252567))) (.lf 588453718 591177274)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B1b_sub_173_p0 c4_B1b_sub_173_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B1b_sub_173_p2 c4_B1b_sub_173_p3))

private theorem c4_B1b_sub_174_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 763317443 795470879) (.lf 842281317 879369994)) (.spT (.lf 754424424 775186874) (.lf 832468330 858108524))) (.spC (.lf 1143636912 1196838271) (.lf 1143636912 1196838271))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_174_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 748773742 761862877) (.lf 826233094 842549702)) (.spT (.lf 747966873 752202477) (.lf 826233094 831275567))) (.lf 1133376511 1150921662)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_174 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 763317443 795470879) (.lf 842281317 879369994)) (.spT (.lf 754424424 775186874) (.lf 832468330 858108524))) (.spC (.lf 1143636912 1196838271) (.lf 1143636912 1196838271))) (.spT (.spC (.spT (.lf 748773742 761862877) (.lf 826233094 842549702)) (.spT (.lf 747966873 752202477) (.lf 826233094 831275567))) (.lf 1133376511 1150921662))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B1b_sub_174_p0 c4_B1b_sub_174_p1)

private theorem c4_B1b_sub_175_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1434724976 1513570721) (.lf 1711817783 1815293999)) (.spT (.lf 1426351095 1453114653) (.lf 1704887467 1740833544))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_175_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1968035375 2107166475) (.spC (.lf 2208935970 2378690028) (.lf 2208935970 2378690028))) (.spT (.lf 1967780681 2011142911) (.lf 2213241889 2268877179))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_175 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1434724976 1513570721) (.lf 1711817783 1815293999)) (.spT (.lf 1426351095 1453114653) (.lf 1704887467 1740833544))) (.spC (.spT (.lf 1968035375 2107166475) (.spC (.lf 2208935970 2378690028) (.lf 2208935970 2378690028))) (.spT (.lf 1967780681 2011142911) (.lf 2213241889 2268877179)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B1b_sub_175_p0 c4_B1b_sub_175_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 211671933 211671933) (.lf 228625811 235010240)) (.spT (.lf 210383943 210383943) (.lf 227511650 233338999))) (.lf 320324356 320324356)) (.spT (.spC (.spT (.lf 209198168 209198168) (.lf 226401824 231855667)) (.spT (.lf 208110938 208110938) (.lf 225519166 230531680))) (.lf 316722908 316722908))) (.spC (.spT (.spC (.spT (.lf 207118955 207118955) (.lf 224649953 229070810)) (.spT (.lf 206219263 206219263) (.lf 223773270 227974957))) (.lf 313710092 313710092)) (.spT (.spC (.spT (.lf 205409226 205409226) (.lf 223118745 226946043)) (.spT (.lf 204686507 204686507) (.lf 222574553 225857658))) (.lf 311249905 311249905)))) (.spC (.spC (.spT (.spC (.spT (.lf 204049047 204049047) (.lf 222048040 224963011)) (.spT (.lf 203495055 203495055) (.lf 221614353 224095636))) (.lf 309313875 309313875)) (.spT (.spC (.spT (.lf 203022987 203022987) (.lf 221317699 223476854)) (.spT (.lf 202631544 202631544) (.lf 221101989 222829726))) (.lf 307880169 307880169))) (.spC (.spT (.spC (.spT (.lf 202319655 202319655) (.lf 220994451 222258819)) (.spT (.lf 202086472 202086472) (.lf 220886701 221935571))) (.lf 306932940 306932940)) (.spT (.spC (.spT (.lf 201931364 201931364) (.lf 220886754 221450428)) (.spT (.lf 201853915 201853915) (.lf 220994556 221234823))) (.lf 306461870 306461870))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 396158407 409761199) (.lf 439032693 453492971)) (.spT (.lf 393161369 404218344) (.lf 434770240 447525536))) (.lf 600914723 622642979)) (.spT (.spC (.spT (.lf 391055172 399911202) (.lf 431509155 442050768)) (.spT (.lf 388953752 395921633) (.lf 429190347 437834752))) (.lf 593614940 608255456))) (.spC (.spT (.spC (.spT (.lf 386723878 391922947) (.lf 427651458 433685784)) (.spT (.lf 385593106 389335767) (.lf 426401016 430976491))) (.lf 589604165 598775261)) (.spT (.spC (.spT (.lf 385216918 387940473) (.lf 425985015 428708571)) (.spT (.lf 385593106 386444657) (.lf 426401016 427252567))) (.lf 588453718 591177274)))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 763317443 795470879) (.lf 842281317 879369994)) (.spT (.lf 754424424 775186874) (.lf 832468330 858108524))) (.spC (.lf 1143636912 1196838271) (.lf 1143636912 1196838271))) (.spT (.spC (.spT (.lf 748773742 761862877) (.lf 826233094 842549702)) (.spT (.lf 747966873 752202477) (.lf 826233094 831275567))) (.lf 1133376511 1150921662))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1434724976 1513570721) (.lf 1711817783 1815293999)) (.spT (.lf 1426351095 1453114653) (.lf 1704887467 1740833544))) (.spC (.spT (.lf 1968035375 2107166475) (.spC (.lf 2208935970 2378690028) (.lf 2208935970 2378690028))) (.spT (.lf 1967780681 2011142911) (.lf 2213241889 2268877179)))) = true) :=
  ⟨c4_B1b_sub_172, c4_B1b_sub_173, c4_B1b_sub_174, c4_B1b_sub_175⟩
