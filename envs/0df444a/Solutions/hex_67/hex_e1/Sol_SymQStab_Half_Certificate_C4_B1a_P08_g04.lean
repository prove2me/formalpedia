-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P08_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:11.829276+00:00
-- url     : https://prove2.me/submissions/66817713-f7c0-4cdc-9b5b-ea7b73f4611b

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

private theorem c4_B1a_sub_160_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15353415 15353415) (.lf 16572387 16919275)) (.spT (.lf 15344216 15344216) (.lf 16564323 16911211))) (.lf 22495140 22495140)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15335056 15335056) (.lf 16556211 16903225)) (.spT (.lf 15325935 15325935) (.lf 16540114 16887127))) (.lf 22468291 22468291)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28212203 28212203) (.lf 30667660 31319990)) (.spT (.lf 28178530 28178530) (.lf 30637711 31290041))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15316853 15316853) (.lf 16540027 16877938)) (.spT (.lf 15307809 15307809) (.lf 16523945 16869897))) (.lf 22441669 22441669)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15298804 15298804) (.lf 16515873 16860504)) (.spT (.lf 15289837 15289837) (.lf 16499807 16844438))) (.lf 22415272 22415272)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28145143 28145143) (.lf 30607820 31247748)) (.spT (.lf 28112038 28112038) (.lf 30577930 31217857))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15280908 15280908) (.lf 16499729 16838671)) (.spT (.lf 15272017 15272017) (.lf 16483678 16822620))) (.lf 22389100 22389100)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15263164 15263164) (.lf 16475630 16814634)) (.spT (.lf 15254349 15254349) (.lf 16467612 16806617))) (.lf 22363150 22363150)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28079214 28079214) (.lf 30533182 31182773)) (.spT (.lf 28046669 28046669) (.lf 30488433 31138024))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15245571 15245571) (.lf 16459525 16794685)) (.spT (.lf 15236831 15236831) (.lf 16451515 16786676))) (.lf 22337422 22337422)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15228129 15228129) (.lf 16443482 16778698)) (.spT (.lf 15219463 15219463) (.lf 16435480 16762694))) (.lf 22311912 22311912)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_160_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28014401 28014401) (.lf 30458718 31095912)) (.spT (.lf 27982409 27982409) (.lf 30428944 31066138))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_160 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15353415 15353415) (.lf 16572387 16919275)) (.spT (.lf 15344216 15344216) (.lf 16564323 16911211))) (.lf 22495140 22495140)) (.spT (.spC (.spT (.lf 15335056 15335056) (.lf 16556211 16903225)) (.spT (.lf 15325935 15325935) (.lf 16540114 16887127))) (.lf 22468291 22468291))) (.spC (.spT (.lf 28212203 28212203) (.lf 30667660 31319990)) (.spT (.lf 28178530 28178530) (.lf 30637711 31290041)))) (.spT (.spC (.spT (.spC (.spT (.lf 15316853 15316853) (.lf 16540027 16877938)) (.spT (.lf 15307809 15307809) (.lf 16523945 16869897))) (.lf 22441669 22441669)) (.spT (.spC (.spT (.lf 15298804 15298804) (.lf 16515873 16860504)) (.spT (.lf 15289837 15289837) (.lf 16499807 16844438))) (.lf 22415272 22415272))) (.spC (.spT (.lf 28145143 28145143) (.lf 30607820 31247748)) (.spT (.lf 28112038 28112038) (.lf 30577930 31217857))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15280908 15280908) (.lf 16499729 16838671)) (.spT (.lf 15272017 15272017) (.lf 16483678 16822620))) (.lf 22389100 22389100)) (.spT (.spC (.spT (.lf 15263164 15263164) (.lf 16475630 16814634)) (.spT (.lf 15254349 15254349) (.lf 16467612 16806617))) (.lf 22363150 22363150))) (.spC (.spT (.lf 28079214 28079214) (.lf 30533182 31182773)) (.spT (.lf 28046669 28046669) (.lf 30488433 31138024)))) (.spT (.spC (.spT (.spC (.spT (.lf 15245571 15245571) (.lf 16459525 16794685)) (.spT (.lf 15236831 15236831) (.lf 16451515 16786676))) (.lf 22337422 22337422)) (.spT (.spC (.spT (.lf 15228129 15228129) (.lf 16443482 16778698)) (.spT (.lf 15219463 15219463) (.lf 16435480 16762694))) (.lf 22311912 22311912))) (.spC (.spT (.lf 28014401 28014401) (.lf 30458718 31095912)) (.spT (.lf 27982409 27982409) (.lf 30428944 31066138)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩) (by decide +kernel) c4_B1a_sub_160_p0 c4_B1a_sub_160_p1) c4_B1a_sub_160_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩) (by decide +kernel) c4_B1a_sub_160_p3 c4_B1a_sub_160_p4) c4_B1a_sub_160_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩) (by decide +kernel) c4_B1a_sub_160_p6 c4_B1a_sub_160_p7) c4_B1a_sub_160_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩) (by decide +kernel) c4_B1a_sub_160_p9 c4_B1a_sub_160_p10) c4_B1a_sub_160_p11)))

private theorem c4_B1a_sub_161_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15210835 15210835) (.lf 16419445 16755557)) (.spT (.lf 15202243 15202243) (.lf 16419445 16747563))) (.lf 22286621 22286621)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15193689 15193689) (.lf 16411428 16733012)) (.spT (.lf 15185171 15185171) (.lf 16395463 16725030))) (.lf 22261546 22261546)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27950690 27950690) (.lf 30399429 31014330)) (.spT (.lf 27919242 27919242) (.lf 30369742 30984643))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15176690 15176690) (.lf 16395401 16719251)) (.spT (.lf 15168246 15168246) (.lf 16379452 16703302))) (.lf 22236686 22236686)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15159837 15159837) (.lf 16371455 16695359)) (.spT (.lf 15151465 15151465) (.lf 16363488 16687392))) (.lf 22212040 22212040)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27888064 27888064) (.lf 30346918 30949859)) (.spT (.lf 27857155 27857155) (.lf 30302594 30920310))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15143130 15143130) (.lf 16355436 16679699)) (.spT (.lf 15134830 15134830) (.lf 16347481 16663789))) (.lf 22187606 22187606)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15126566 15126566) (.lf 16339526 16655834)) (.spT (.lf 15118338 15118338) (.lf 16339526 16655834))) (.lf 22163383 22163383)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27826511 27826511) (.lf 30266164 30882682)) (.spT (.lf 27796132 27796132) (.lf 30251378 30838325))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15110145 15110145) (.lf 16323546 16638305)) (.spT (.lf 15101989 15101989) (.lf 16315603 16630361))) (.lf 22139369 22139369)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15093867 15093867) (.lf 16307582 16617269)) (.spT (.lf 15085781 15085781) (.lf 16299654 16609341))) (.lf 22115564 22115564)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_161_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27766015 27766015) (.lf 30213904 30807045)) (.spT (.lf 27736160 27736160) (.lf 30169753 30777611))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_161 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15210835 15210835) (.lf 16419445 16755557)) (.spT (.lf 15202243 15202243) (.lf 16419445 16747563))) (.lf 22286621 22286621)) (.spT (.spC (.spT (.lf 15193689 15193689) (.lf 16411428 16733012)) (.spT (.lf 15185171 15185171) (.lf 16395463 16725030))) (.lf 22261546 22261546))) (.spC (.spT (.lf 27950690 27950690) (.lf 30399429 31014330)) (.spT (.lf 27919242 27919242) (.lf 30369742 30984643)))) (.spT (.spC (.spT (.spC (.spT (.lf 15176690 15176690) (.lf 16395401 16719251)) (.spT (.lf 15168246 15168246) (.lf 16379452 16703302))) (.lf 22236686 22236686)) (.spT (.spC (.spT (.lf 15159837 15159837) (.lf 16371455 16695359)) (.spT (.lf 15151465 15151465) (.lf 16363488 16687392))) (.lf 22212040 22212040))) (.spC (.spT (.lf 27888064 27888064) (.lf 30346918 30949859)) (.spT (.lf 27857155 27857155) (.lf 30302594 30920310))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15143130 15143130) (.lf 16355436 16679699)) (.spT (.lf 15134830 15134830) (.lf 16347481 16663789))) (.lf 22187606 22187606)) (.spT (.spC (.spT (.lf 15126566 15126566) (.lf 16339526 16655834)) (.spT (.lf 15118338 15118338) (.lf 16339526 16655834))) (.lf 22163383 22163383))) (.spC (.spT (.lf 27826511 27826511) (.lf 30266164 30882682)) (.spT (.lf 27796132 27796132) (.lf 30251378 30838325)))) (.spT (.spC (.spT (.spC (.spT (.lf 15110145 15110145) (.lf 16323546 16638305)) (.spT (.lf 15101989 15101989) (.lf 16315603 16630361))) (.lf 22139369 22139369)) (.spT (.spC (.spT (.lf 15093867 15093867) (.lf 16307582 16617269)) (.spT (.lf 15085781 15085781) (.lf 16299654 16609341))) (.lf 22115564 22115564))) (.spC (.spT (.lf 27766015 27766015) (.lf 30213904 30807045)) (.spT (.lf 27736160 27736160) (.lf 30169753 30777611)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩) (by decide +kernel) c4_B1a_sub_161_p0 c4_B1a_sub_161_p1) c4_B1a_sub_161_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩) (by decide +kernel) c4_B1a_sub_161_p3 c4_B1a_sub_161_p4) c4_B1a_sub_161_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩) (by decide +kernel) c4_B1a_sub_161_p6 c4_B1a_sub_161_p7) c4_B1a_sub_161_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩) (by decide +kernel) c4_B1a_sub_161_p9 c4_B1a_sub_161_p10) c4_B1a_sub_161_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15353415 15353415) (.lf 16572387 16919275)) (.spT (.lf 15344216 15344216) (.lf 16564323 16911211))) (.lf 22495140 22495140)) (.spT (.spC (.spT (.lf 15335056 15335056) (.lf 16556211 16903225)) (.spT (.lf 15325935 15325935) (.lf 16540114 16887127))) (.lf 22468291 22468291))) (.spC (.spT (.lf 28212203 28212203) (.lf 30667660 31319990)) (.spT (.lf 28178530 28178530) (.lf 30637711 31290041)))) (.spT (.spC (.spT (.spC (.spT (.lf 15316853 15316853) (.lf 16540027 16877938)) (.spT (.lf 15307809 15307809) (.lf 16523945 16869897))) (.lf 22441669 22441669)) (.spT (.spC (.spT (.lf 15298804 15298804) (.lf 16515873 16860504)) (.spT (.lf 15289837 15289837) (.lf 16499807 16844438))) (.lf 22415272 22415272))) (.spC (.spT (.lf 28145143 28145143) (.lf 30607820 31247748)) (.spT (.lf 28112038 28112038) (.lf 30577930 31217857))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15280908 15280908) (.lf 16499729 16838671)) (.spT (.lf 15272017 15272017) (.lf 16483678 16822620))) (.lf 22389100 22389100)) (.spT (.spC (.spT (.lf 15263164 15263164) (.lf 16475630 16814634)) (.spT (.lf 15254349 15254349) (.lf 16467612 16806617))) (.lf 22363150 22363150))) (.spC (.spT (.lf 28079214 28079214) (.lf 30533182 31182773)) (.spT (.lf 28046669 28046669) (.lf 30488433 31138024)))) (.spT (.spC (.spT (.spC (.spT (.lf 15245571 15245571) (.lf 16459525 16794685)) (.spT (.lf 15236831 15236831) (.lf 16451515 16786676))) (.lf 22337422 22337422)) (.spT (.spC (.spT (.lf 15228129 15228129) (.lf 16443482 16778698)) (.spT (.lf 15219463 15219463) (.lf 16435480 16762694))) (.lf 22311912 22311912))) (.spC (.spT (.lf 28014401 28014401) (.lf 30458718 31095912)) (.spT (.lf 27982409 27982409) (.lf 30428944 31066138)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15210835 15210835) (.lf 16419445 16755557)) (.spT (.lf 15202243 15202243) (.lf 16419445 16747563))) (.lf 22286621 22286621)) (.spT (.spC (.spT (.lf 15193689 15193689) (.lf 16411428 16733012)) (.spT (.lf 15185171 15185171) (.lf 16395463 16725030))) (.lf 22261546 22261546))) (.spC (.spT (.lf 27950690 27950690) (.lf 30399429 31014330)) (.spT (.lf 27919242 27919242) (.lf 30369742 30984643)))) (.spT (.spC (.spT (.spC (.spT (.lf 15176690 15176690) (.lf 16395401 16719251)) (.spT (.lf 15168246 15168246) (.lf 16379452 16703302))) (.lf 22236686 22236686)) (.spT (.spC (.spT (.lf 15159837 15159837) (.lf 16371455 16695359)) (.spT (.lf 15151465 15151465) (.lf 16363488 16687392))) (.lf 22212040 22212040))) (.spC (.spT (.lf 27888064 27888064) (.lf 30346918 30949859)) (.spT (.lf 27857155 27857155) (.lf 30302594 30920310))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15143130 15143130) (.lf 16355436 16679699)) (.spT (.lf 15134830 15134830) (.lf 16347481 16663789))) (.lf 22187606 22187606)) (.spT (.spC (.spT (.lf 15126566 15126566) (.lf 16339526 16655834)) (.spT (.lf 15118338 15118338) (.lf 16339526 16655834))) (.lf 22163383 22163383))) (.spC (.spT (.lf 27826511 27826511) (.lf 30266164 30882682)) (.spT (.lf 27796132 27796132) (.lf 30251378 30838325)))) (.spT (.spC (.spT (.spC (.spT (.lf 15110145 15110145) (.lf 16323546 16638305)) (.spT (.lf 15101989 15101989) (.lf 16315603 16630361))) (.lf 22139369 22139369)) (.spT (.spC (.spT (.lf 15093867 15093867) (.lf 16307582 16617269)) (.spT (.lf 15085781 15085781) (.lf 16299654 16609341))) (.lf 22115564 22115564))) (.spC (.spT (.lf 27766015 27766015) (.lf 30213904 30807045)) (.spT (.lf 27736160 27736160) (.lf 30169753 30777611)))))) = true) :=
  ⟨c4_B1a_sub_160, c4_B1a_sub_161⟩
