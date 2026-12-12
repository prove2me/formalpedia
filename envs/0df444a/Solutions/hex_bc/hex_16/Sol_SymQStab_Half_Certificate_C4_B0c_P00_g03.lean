-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:38.435155+00:00
-- url     : https://prove2.me/submissions/41414cd2-6782-4ef2-9877-c02d75b8bc66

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

private theorem c4_B0c_sub_12_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 168741889 184129116) (.lf 168741889 184129116)) (.spC (.lf 229395655 254891843) (.lf 229395655 254891843))) (.spT (.lf 167309445 182229801) (.lf 198292675 217860516))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_12_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 174366206 174366206) (.lf 198003528 217184644)) (.spT (.lf 174061959 174061959) (.lf 197906894 216894741))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_12_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 173966371 173966371) (.lf 198002491 216798106)) (.spT (.lf 174023851 174023851) (.lf 198292675 216894835))) (.spC (.spT (.lf 174195667 174195667) (.lf 198680345 217088480)) (.spT (.lf 174454131 174454131) (.lf 199165879 217476907)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_12 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 168741889 184129116) (.lf 168741889 184129116)) (.spC (.lf 229395655 254891843) (.lf 229395655 254891843))) (.spT (.lf 167309445 182229801) (.lf 198292675 217860516))) (.spC (.spT (.lf 174366206 174366206) (.lf 198003528 217184644)) (.spT (.lf 174061959 174061959) (.lf 197906894 216894741)))) (.spC (.spC (.spT (.lf 173966371 173966371) (.lf 198002491 216798106)) (.spT (.lf 174023851 174023851) (.lf 198292675 216894835))) (.spC (.spT (.lf 174195667 174195667) (.lf 198680345 217088480)) (.spT (.lf 174454131 174454131) (.lf 199165879 217476907))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B0c_sub_12_p0 c4_B0c_sub_12_p1) c4_B0c_sub_12_p2)

private theorem c4_B0c_sub_13_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 316949169 362428916) (.lf 316949169 362428916)) (.spC (.lf 432870392 513566714) (.lf 432870392 513566714))) (.spT (.spC (.lf 317723727 361511638) (.lf 317723727 361511638)) (.lf 376561454 436529741))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_13_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 319430792 362025856) (.lf 319430792 362025856)) (.lf 378584642 437447015)) (.spT (.spC (.lf 321464387 363399691) (.lf 321464387 363399691)) (.lf 380994829 439301005))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_13 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 316949169 362428916) (.lf 316949169 362428916)) (.spC (.lf 432870392 513566714) (.lf 432870392 513566714))) (.spT (.spC (.lf 317723727 361511638) (.lf 317723727 361511638)) (.lf 376561454 436529741))) (.spC (.spT (.spC (.lf 319430792 362025856) (.lf 319430792 362025856)) (.lf 378584642 437447015)) (.spT (.spC (.lf 321464387 363399691) (.lf 321464387 363399691)) (.lf 380994829 439301005)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B0c_sub_13_p0 c4_B0c_sub_13_p1)

theorem c4_B0c_sub_14 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 603019396 753770790) (.lf 603019396 753770790)) (.lf 708132869 919739431)) (.spT (.spC (.lf 609406155 757509779) (.lf 609406155 757509779)) (.lf 825647048 1102933544))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_15 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1121692449 1683202397) (.spT (.lf 1033097470 1486231005) (.lf 1132646477 1691965619))) (.lf 1311202132 2113440597)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_17_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16120094 16120094) (.lf 17870121 18547722)) (.spT (.lf 16069910 16069910) (.lf 17826536 18495419))) (.spT (.lf 15995375 15995375) (.lf 17748285 18408452))) (.lf 26479977 26479977)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15897353 15897353) (.lf 17654503 18311543)) (.spT (.lf 15800851 15800851) (.lf 17568635 18217088))) (.lf 26296064 26296064)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15705831 15705831) (.lf 17474758 18124610)) (.spT (.lf 15612262 15612262) (.lf 17381310 18031162))) (.lf 26118156 26118156)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15520109 15520109) (.lf 17296622 17935413)) (.spT (.lf 15429340 15429340) (.lf 17203901 17842692))) (.lf 25945976 25945976)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15339924 15339924) (.lf 17120932 17750555)) (.spT (.lf 15251831 15251831) (.lf 17037496 17658776))) (.lf 25779265 25779265)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15165032 15165032) (.lf 16946562 17577559)) (.spT (.lf 15079499 15079499) (.lf 16863977 17486715))) (.lf 25617777 25617777)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14995202 14995202) (.lf 16790240 17410246)) (.spT (.lf 14912117 14912117) (.lf 16708655 17320502))) (.lf 25461284 25461284)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14830217 14830217) (.lf 16635347 17240344)) (.spT (.lf 14749476 14749476) (.lf 16554357 17159354))) (.lf 25309567 25309567)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14669869 14669869) (.lf 16483095 17063906)) (.spT (.lf 14591374 14591374) (.lf 16403080 16999894))) (.lf 25162424 25162424)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14513967 14513967) (.lf 16323119 16911130)) (.spT (.lf 14437625 14437625) (.lf 16259543 16847554))) (.lf 25019660 25019660)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14362327 14362327) (.lf 16180357 16769580)) (.spT (.lf 14288050 14288050) (.lf 16109356 16698579))) (.lf 24881093 24881093)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14214775 14214775) (.lf 16038754 16609337)) (.spT (.lf 14142480 14142480) (.lf 15960363 16546625))) (.lf 24746552 24746552)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p12 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14071147 14071147) (.lf 15904243 16470854)) (.spT (.lf 14000756 14000756) (.lf 15827188 16393798))) (.lf 24615872 24615872)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p13 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13931289 13931289) (.lf 15780594 16328806)) (.spT (.lf 13862728 13862728) (.lf 15696329 16259862))) (.lf 24488900 24488900)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p14 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13795054 13795054) (.lf 15635303 16199800)) (.spT (.lf 13728251 13728251) (.lf 15574406 16123679))) (.lf 24365489 24365489)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_17_p15 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13662301 13662301) (.lf 15506138 16056579)) (.spT (.lf 13597190 13597190) (.lf 15445626 15996068))) (.lf 24245501 24245501)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_17 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16120094 16120094) (.lf 17870121 18547722)) (.spT (.lf 16069910 16069910) (.lf 17826536 18495419))) (.spT (.lf 15995375 15995375) (.lf 17748285 18408452))) (.lf 26479977 26479977)) (.spT (.spC (.spT (.lf 15897353 15897353) (.lf 17654503 18311543)) (.spT (.lf 15800851 15800851) (.lf 17568635 18217088))) (.lf 26296064 26296064))) (.spC (.spT (.spC (.spT (.lf 15705831 15705831) (.lf 17474758 18124610)) (.spT (.lf 15612262 15612262) (.lf 17381310 18031162))) (.lf 26118156 26118156)) (.spT (.spC (.spT (.lf 15520109 15520109) (.lf 17296622 17935413)) (.spT (.lf 15429340 15429340) (.lf 17203901 17842692))) (.lf 25945976 25945976)))) (.spC (.spC (.spT (.spC (.spT (.lf 15339924 15339924) (.lf 17120932 17750555)) (.spT (.lf 15251831 15251831) (.lf 17037496 17658776))) (.lf 25779265 25779265)) (.spT (.spC (.spT (.lf 15165032 15165032) (.lf 16946562 17577559)) (.spT (.lf 15079499 15079499) (.lf 16863977 17486715))) (.lf 25617777 25617777))) (.spC (.spT (.spC (.spT (.lf 14995202 14995202) (.lf 16790240 17410246)) (.spT (.lf 14912117 14912117) (.lf 16708655 17320502))) (.lf 25461284 25461284)) (.spT (.spC (.spT (.lf 14830217 14830217) (.lf 16635347 17240344)) (.spT (.lf 14749476 14749476) (.lf 16554357 17159354))) (.lf 25309567 25309567))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14669869 14669869) (.lf 16483095 17063906)) (.spT (.lf 14591374 14591374) (.lf 16403080 16999894))) (.lf 25162424 25162424)) (.spT (.spC (.spT (.lf 14513967 14513967) (.lf 16323119 16911130)) (.spT (.lf 14437625 14437625) (.lf 16259543 16847554))) (.lf 25019660 25019660))) (.spC (.spT (.spC (.spT (.lf 14362327 14362327) (.lf 16180357 16769580)) (.spT (.lf 14288050 14288050) (.lf 16109356 16698579))) (.lf 24881093 24881093)) (.spT (.spC (.spT (.lf 14214775 14214775) (.lf 16038754 16609337)) (.spT (.lf 14142480 14142480) (.lf 15960363 16546625))) (.lf 24746552 24746552)))) (.spC (.spC (.spT (.spC (.spT (.lf 14071147 14071147) (.lf 15904243 16470854)) (.spT (.lf 14000756 14000756) (.lf 15827188 16393798))) (.lf 24615872 24615872)) (.spT (.spC (.spT (.lf 13931289 13931289) (.lf 15780594 16328806)) (.spT (.lf 13862728 13862728) (.lf 15696329 16259862))) (.lf 24488900 24488900))) (.spC (.spT (.spC (.spT (.lf 13795054 13795054) (.lf 15635303 16199800)) (.spT (.lf 13728251 13728251) (.lf 15574406 16123679))) (.lf 24365489 24365489)) (.spT (.spC (.spT (.lf 13662301 13662301) (.lf 15506138 16056579)) (.spT (.lf 13597190 13597190) (.lf 15445626 15996068))) (.lf 24245501 24245501)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p0 c4_B0c_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p2 c4_B0c_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p4 c4_B0c_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p6 c4_B0c_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p8 c4_B0c_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p10 c4_B0c_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p12 c4_B0c_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B0c_sub_17_p14 c4_B0c_sub_17_p15))))

private theorem c4_B0c_sub_18_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13532900 13532900) (.lf 15388440 15935759)) (.spT (.lf 13469416 13469416) (.lf 15313227 15860547))) (.lf 24128804 24128804)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13406723 13406723) (.lf 15260072 15805294)) (.spT (.lf 13344806 13344806) (.lf 15200520 15745742))) (.lf 24015273 24015273)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13283651 13283651) (.lf 15154262 15685866)) (.spT (.lf 13223245 13223245) (.lf 15087990 15619593))) (.lf 23904789 23904789)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13163572 13163572) (.lf 15036531 15569100)) (.spT (.lf 13104620 13104620) (.lf 14977966 15495894))) (.lf 23797239 23797239)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13046376 13046376) (.lf 14919361 15445707)) (.spT (.lf 12988828 12988828) (.lf 14861139 15380207))) (.lf 23692516 23692516)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12931961 12931961) (.lf 14803257 15321630)) (.spT (.lf 12875766 12875766) (.lf 14759846 15278218))) (.lf 23590518 23590518)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12820229 12820229) (.lf 14700654 15217555)) (.spT (.lf 12765340 12765340) (.lf 14643342 15160243))) (.lf 23491147 23491147)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12711087 12711087) (.lf 14600441 15104044)) (.spT (.lf 12657458 12657458) (.lf 14543464 15047067))) (.lf 23394311 23394311)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12604444 12604444) (.lf 14499459 15003485)) (.spT (.lf 12552034 12552034) (.lf 14443040 14947066))) (.lf 23299920 23299920)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12500217 12500217) (.lf 14400727 14894419)) (.spT (.lf 12448983 12448983) (.lf 14344584 14845293))) (.lf 23207891 23207891)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12398323 12398323) (.lf 14302571 14797073)) (.spT (.lf 12348227 12348227) (.lf 14246702 14734220))) (.lf 23118143 23118143)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12298686 12298686) (.lf 14205140 14698394)) (.spT (.lf 12249690 12249690) (.lf 14149542 14628897))) (.lf 23030598 23030598)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p12 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12201231 12201231) (.lf 14112814 14597726)) (.spT (.lf 12153299 12153299) (.lf 14064647 14549560))) (.spC (.lf 22604701 23389511) (.lf 22604701 23389511))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p13 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12105887 12105887) (.lf 14023563 14499680)) (.spT (.lf 12058985 12058985) (.lf 13975630 14451748))) (.spC (.lf 22423463 23278762) (.lf 22423463 23278762))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p14 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12012586 12012586) (.lf 13933369 14411677)) (.spT (.lf 11966681 11966681) (.lf 13885791 14364100))) (.spC (.lf 22384982 23203890) (.lf 22384982 23203890))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_18_p15 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11921263 11921263) (.lf 13843732 14313806)) (.spT (.lf 11876323 11876323) (.lf 13803214 14273288))) (.spC (.lf 22297711 23107091) (.lf 22297711 23107091))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_18 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13532900 13532900) (.lf 15388440 15935759)) (.spT (.lf 13469416 13469416) (.lf 15313227 15860547))) (.lf 24128804 24128804)) (.spT (.spC (.spT (.lf 13406723 13406723) (.lf 15260072 15805294)) (.spT (.lf 13344806 13344806) (.lf 15200520 15745742))) (.lf 24015273 24015273))) (.spC (.spT (.spC (.spT (.lf 13283651 13283651) (.lf 15154262 15685866)) (.spT (.lf 13223245 13223245) (.lf 15087990 15619593))) (.lf 23904789 23904789)) (.spT (.spC (.spT (.lf 13163572 13163572) (.lf 15036531 15569100)) (.spT (.lf 13104620 13104620) (.lf 14977966 15495894))) (.lf 23797239 23797239)))) (.spC (.spC (.spT (.spC (.spT (.lf 13046376 13046376) (.lf 14919361 15445707)) (.spT (.lf 12988828 12988828) (.lf 14861139 15380207))) (.lf 23692516 23692516)) (.spT (.spC (.spT (.lf 12931961 12931961) (.lf 14803257 15321630)) (.spT (.lf 12875766 12875766) (.lf 14759846 15278218))) (.lf 23590518 23590518))) (.spC (.spT (.spC (.spT (.lf 12820229 12820229) (.lf 14700654 15217555)) (.spT (.lf 12765340 12765340) (.lf 14643342 15160243))) (.lf 23491147 23491147)) (.spT (.spC (.spT (.lf 12711087 12711087) (.lf 14600441 15104044)) (.spT (.lf 12657458 12657458) (.lf 14543464 15047067))) (.lf 23394311 23394311))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12604444 12604444) (.lf 14499459 15003485)) (.spT (.lf 12552034 12552034) (.lf 14443040 14947066))) (.lf 23299920 23299920)) (.spT (.spC (.spT (.lf 12500217 12500217) (.lf 14400727 14894419)) (.spT (.lf 12448983 12448983) (.lf 14344584 14845293))) (.lf 23207891 23207891))) (.spC (.spT (.spC (.spT (.lf 12398323 12398323) (.lf 14302571 14797073)) (.spT (.lf 12348227 12348227) (.lf 14246702 14734220))) (.lf 23118143 23118143)) (.spT (.spC (.spT (.lf 12298686 12298686) (.lf 14205140 14698394)) (.spT (.lf 12249690 12249690) (.lf 14149542 14628897))) (.lf 23030598 23030598)))) (.spC (.spC (.spT (.spC (.spT (.lf 12201231 12201231) (.lf 14112814 14597726)) (.spT (.lf 12153299 12153299) (.lf 14064647 14549560))) (.spC (.lf 22604701 23389511) (.lf 22604701 23389511))) (.spT (.spC (.spT (.lf 12105887 12105887) (.lf 14023563 14499680)) (.spT (.lf 12058985 12058985) (.lf 13975630 14451748))) (.spC (.lf 22423463 23278762) (.lf 22423463 23278762)))) (.spC (.spT (.spC (.spT (.lf 12012586 12012586) (.lf 13933369 14411677)) (.spT (.lf 11966681 11966681) (.lf 13885791 14364100))) (.spC (.lf 22384982 23203890) (.lf 22384982 23203890))) (.spT (.spC (.spT (.lf 11921263 11921263) (.lf 13843732 14313806)) (.spT (.lf 11876323 11876323) (.lf 13803214 14273288))) (.spC (.lf 22297711 23107091) (.lf 22297711 23107091))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p0 c4_B0c_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p2 c4_B0c_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p4 c4_B0c_sub_18_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p6 c4_B0c_sub_18_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p8 c4_B0c_sub_18_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p10 c4_B0c_sub_18_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p12 c4_B0c_sub_18_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B0c_sub_18_p14 c4_B0c_sub_18_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 168741889 184129116) (.lf 168741889 184129116)) (.spC (.lf 229395655 254891843) (.lf 229395655 254891843))) (.spT (.lf 167309445 182229801) (.lf 198292675 217860516))) (.spC (.spT (.lf 174366206 174366206) (.lf 198003528 217184644)) (.spT (.lf 174061959 174061959) (.lf 197906894 216894741)))) (.spC (.spC (.spT (.lf 173966371 173966371) (.lf 198002491 216798106)) (.spT (.lf 174023851 174023851) (.lf 198292675 216894835))) (.spC (.spT (.lf 174195667 174195667) (.lf 198680345 217088480)) (.spT (.lf 174454131 174454131) (.lf 199165879 217476907))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 316949169 362428916) (.lf 316949169 362428916)) (.spC (.lf 432870392 513566714) (.lf 432870392 513566714))) (.spT (.spC (.lf 317723727 361511638) (.lf 317723727 361511638)) (.lf 376561454 436529741))) (.spC (.spT (.spC (.lf 319430792 362025856) (.lf 319430792 362025856)) (.lf 378584642 437447015)) (.spT (.spC (.lf 321464387 363399691) (.lf 321464387 363399691)) (.lf 380994829 439301005)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 603019396 753770790) (.lf 603019396 753770790)) (.lf 708132869 919739431)) (.spT (.spC (.lf 609406155 757509779) (.lf 609406155 757509779)) (.lf 825647048 1102933544))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1121692449 1683202397) (.spT (.lf 1033097470 1486231005) (.lf 1132646477 1691965619))) (.lf 1311202132 2113440597)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16120094 16120094) (.lf 17870121 18547722)) (.spT (.lf 16069910 16069910) (.lf 17826536 18495419))) (.spT (.lf 15995375 15995375) (.lf 17748285 18408452))) (.lf 26479977 26479977)) (.spT (.spC (.spT (.lf 15897353 15897353) (.lf 17654503 18311543)) (.spT (.lf 15800851 15800851) (.lf 17568635 18217088))) (.lf 26296064 26296064))) (.spC (.spT (.spC (.spT (.lf 15705831 15705831) (.lf 17474758 18124610)) (.spT (.lf 15612262 15612262) (.lf 17381310 18031162))) (.lf 26118156 26118156)) (.spT (.spC (.spT (.lf 15520109 15520109) (.lf 17296622 17935413)) (.spT (.lf 15429340 15429340) (.lf 17203901 17842692))) (.lf 25945976 25945976)))) (.spC (.spC (.spT (.spC (.spT (.lf 15339924 15339924) (.lf 17120932 17750555)) (.spT (.lf 15251831 15251831) (.lf 17037496 17658776))) (.lf 25779265 25779265)) (.spT (.spC (.spT (.lf 15165032 15165032) (.lf 16946562 17577559)) (.spT (.lf 15079499 15079499) (.lf 16863977 17486715))) (.lf 25617777 25617777))) (.spC (.spT (.spC (.spT (.lf 14995202 14995202) (.lf 16790240 17410246)) (.spT (.lf 14912117 14912117) (.lf 16708655 17320502))) (.lf 25461284 25461284)) (.spT (.spC (.spT (.lf 14830217 14830217) (.lf 16635347 17240344)) (.spT (.lf 14749476 14749476) (.lf 16554357 17159354))) (.lf 25309567 25309567))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14669869 14669869) (.lf 16483095 17063906)) (.spT (.lf 14591374 14591374) (.lf 16403080 16999894))) (.lf 25162424 25162424)) (.spT (.spC (.spT (.lf 14513967 14513967) (.lf 16323119 16911130)) (.spT (.lf 14437625 14437625) (.lf 16259543 16847554))) (.lf 25019660 25019660))) (.spC (.spT (.spC (.spT (.lf 14362327 14362327) (.lf 16180357 16769580)) (.spT (.lf 14288050 14288050) (.lf 16109356 16698579))) (.lf 24881093 24881093)) (.spT (.spC (.spT (.lf 14214775 14214775) (.lf 16038754 16609337)) (.spT (.lf 14142480 14142480) (.lf 15960363 16546625))) (.lf 24746552 24746552)))) (.spC (.spC (.spT (.spC (.spT (.lf 14071147 14071147) (.lf 15904243 16470854)) (.spT (.lf 14000756 14000756) (.lf 15827188 16393798))) (.lf 24615872 24615872)) (.spT (.spC (.spT (.lf 13931289 13931289) (.lf 15780594 16328806)) (.spT (.lf 13862728 13862728) (.lf 15696329 16259862))) (.lf 24488900 24488900))) (.spC (.spT (.spC (.spT (.lf 13795054 13795054) (.lf 15635303 16199800)) (.spT (.lf 13728251 13728251) (.lf 15574406 16123679))) (.lf 24365489 24365489)) (.spT (.spC (.spT (.lf 13662301 13662301) (.lf 15506138 16056579)) (.spT (.lf 13597190 13597190) (.lf 15445626 15996068))) (.lf 24245501 24245501)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13532900 13532900) (.lf 15388440 15935759)) (.spT (.lf 13469416 13469416) (.lf 15313227 15860547))) (.lf 24128804 24128804)) (.spT (.spC (.spT (.lf 13406723 13406723) (.lf 15260072 15805294)) (.spT (.lf 13344806 13344806) (.lf 15200520 15745742))) (.lf 24015273 24015273))) (.spC (.spT (.spC (.spT (.lf 13283651 13283651) (.lf 15154262 15685866)) (.spT (.lf 13223245 13223245) (.lf 15087990 15619593))) (.lf 23904789 23904789)) (.spT (.spC (.spT (.lf 13163572 13163572) (.lf 15036531 15569100)) (.spT (.lf 13104620 13104620) (.lf 14977966 15495894))) (.lf 23797239 23797239)))) (.spC (.spC (.spT (.spC (.spT (.lf 13046376 13046376) (.lf 14919361 15445707)) (.spT (.lf 12988828 12988828) (.lf 14861139 15380207))) (.lf 23692516 23692516)) (.spT (.spC (.spT (.lf 12931961 12931961) (.lf 14803257 15321630)) (.spT (.lf 12875766 12875766) (.lf 14759846 15278218))) (.lf 23590518 23590518))) (.spC (.spT (.spC (.spT (.lf 12820229 12820229) (.lf 14700654 15217555)) (.spT (.lf 12765340 12765340) (.lf 14643342 15160243))) (.lf 23491147 23491147)) (.spT (.spC (.spT (.lf 12711087 12711087) (.lf 14600441 15104044)) (.spT (.lf 12657458 12657458) (.lf 14543464 15047067))) (.lf 23394311 23394311))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12604444 12604444) (.lf 14499459 15003485)) (.spT (.lf 12552034 12552034) (.lf 14443040 14947066))) (.lf 23299920 23299920)) (.spT (.spC (.spT (.lf 12500217 12500217) (.lf 14400727 14894419)) (.spT (.lf 12448983 12448983) (.lf 14344584 14845293))) (.lf 23207891 23207891))) (.spC (.spT (.spC (.spT (.lf 12398323 12398323) (.lf 14302571 14797073)) (.spT (.lf 12348227 12348227) (.lf 14246702 14734220))) (.lf 23118143 23118143)) (.spT (.spC (.spT (.lf 12298686 12298686) (.lf 14205140 14698394)) (.spT (.lf 12249690 12249690) (.lf 14149542 14628897))) (.lf 23030598 23030598)))) (.spC (.spC (.spT (.spC (.spT (.lf 12201231 12201231) (.lf 14112814 14597726)) (.spT (.lf 12153299 12153299) (.lf 14064647 14549560))) (.spC (.lf 22604701 23389511) (.lf 22604701 23389511))) (.spT (.spC (.spT (.lf 12105887 12105887) (.lf 14023563 14499680)) (.spT (.lf 12058985 12058985) (.lf 13975630 14451748))) (.spC (.lf 22423463 23278762) (.lf 22423463 23278762)))) (.spC (.spT (.spC (.spT (.lf 12012586 12012586) (.lf 13933369 14411677)) (.spT (.lf 11966681 11966681) (.lf 13885791 14364100))) (.spC (.lf 22384982 23203890) (.lf 22384982 23203890))) (.spT (.spC (.spT (.lf 11921263 11921263) (.lf 13843732 14313806)) (.spT (.lf 11876323 11876323) (.lf 13803214 14273288))) (.spC (.lf 22297711 23107091) (.lf 22297711 23107091))))))) = true) :=
  ⟨c4_B0c_sub_12, c4_B0c_sub_13, c4_B0c_sub_14, c4_B0c_sub_15, c4_B0c_bot_s0_2, c4_B0c_sub_17, c4_B0c_sub_18⟩
