-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:49.846589+00:00
-- url     : https://prove2.me/submissions/3d73d743-d351-4672-85ca-8aa64299ce64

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

private theorem c4_B0c_sub_71_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9775445 9775445) (.lf 12526466 12526466)) (.spT (.lf 9762218 9762218) (.lf 12514444 12514444))) (.spC (.spT (.lf 15277487 15277487) (.lf 16441912 16855082)) (.spT (.lf 15266669 15266669) (.lf 16433888 16847057)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9749046 9749046) (.lf 12502474 12502474)) (.spT (.lf 9735927 9735927) (.lf 12490558 12490558))) (.spC (.spT (.lf 15255902 15255902) (.lf 16423101 16840254)) (.spT (.lf 15245188 15245188) (.lf 16415106 16832259)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22151130 22151130) (.lf 27654376 27654376)) (.spT (.lf 22135613 22135613) (.lf 27643671 27643671))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9722862 9722862) (.lf 12478694 12478694)) (.spT (.lf 9709850 9709850) (.lf 12466882 12466882))) (.spC (.spT (.lf 15234526 15234526) (.lf 16404583 16821801)) (.spT (.lf 15223914 15223914) (.lf 16388563 16805781)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9696891 9696891) (.lf 12455123 12455123)) (.spT (.lf 9683985 9683985) (.lf 12443415 12443415))) (.spC (.spT (.lf 15213354 15213354) (.lf 16380588 16797696)) (.spT (.lf 15202845 15202845) (.lf 16372590 16789698)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22120293 22120293) (.lf 27633157 27633157)) (.spT (.lf 22105169 22105169) (.lf 27622831 27622831))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9671131 9671131) (.lf 12431758 12431758)) (.spT (.lf 9658329 9658329) (.lf 12420153 12420153))) (.spC (.spT (.lf 15192385 15192385) (.lf 16362544 16781141)) (.spT (.lf 15181976 15181976) (.lf 16354559 16773155)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9645578 9645578) (.lf 12408598 12408598)) (.spT (.lf 9507801 9745531) (.lf 12397093 12397093))) (.spC (.spT (.lf 15171617 15171617) (.lf 16346713 16762449)) (.spT (.lf 15161308 15161308) (.lf 16330772 16746509)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22090239 22090239) (.lf 27612690 27612690)) (.spT (.lf 22075499 22075499) (.lf 27602733 27602733))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9498489 9736671) (.lf 12385639 12385639)) (.spT (.lf 9489249 9727462) (.lf 12374234 12374234))) (.spC (.spT (.lf 15151047 15151047) (.lf 16320076 16738617)) (.spT (.lf 15140836 15140836) (.lf 16312096 16730636)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.lf 9475403 9713740) (.lf 12362879 12362879)) (.spT (.spC (.lf 9466172 9704540) (.lf 9466172 9704540)) (.lf 12351574 12351574))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15130673 15130673) (.lf 16306893 16725314)) (.spT (.lf 15120558 15120558) (.lf 16290999 16709421))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_71_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22060948 22060948) (.lf 27592957 27592957)) (.spT (.lf 22046582 22046582) (.lf 27583360 27583360))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_71 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9775445 9775445) (.lf 12526466 12526466)) (.spT (.lf 9762218 9762218) (.lf 12514444 12514444))) (.spC (.spT (.lf 15277487 15277487) (.lf 16441912 16855082)) (.spT (.lf 15266669 15266669) (.lf 16433888 16847057)))) (.spT (.spC (.spT (.lf 9749046 9749046) (.lf 12502474 12502474)) (.spT (.lf 9735927 9735927) (.lf 12490558 12490558))) (.spC (.spT (.lf 15255902 15255902) (.lf 16423101 16840254)) (.spT (.lf 15245188 15245188) (.lf 16415106 16832259))))) (.spC (.spT (.lf 22151130 22151130) (.lf 27654376 27654376)) (.spT (.lf 22135613 22135613) (.lf 27643671 27643671)))) (.spT (.spC (.spT (.spC (.spT (.lf 9722862 9722862) (.lf 12478694 12478694)) (.spT (.lf 9709850 9709850) (.lf 12466882 12466882))) (.spC (.spT (.lf 15234526 15234526) (.lf 16404583 16821801)) (.spT (.lf 15223914 15223914) (.lf 16388563 16805781)))) (.spT (.spC (.spT (.lf 9696891 9696891) (.lf 12455123 12455123)) (.spT (.lf 9683985 9683985) (.lf 12443415 12443415))) (.spC (.spT (.lf 15213354 15213354) (.lf 16380588 16797696)) (.spT (.lf 15202845 15202845) (.lf 16372590 16789698))))) (.spC (.spT (.lf 22120293 22120293) (.lf 27633157 27633157)) (.spT (.lf 22105169 22105169) (.lf 27622831 27622831))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9671131 9671131) (.lf 12431758 12431758)) (.spT (.lf 9658329 9658329) (.lf 12420153 12420153))) (.spC (.spT (.lf 15192385 15192385) (.lf 16362544 16781141)) (.spT (.lf 15181976 15181976) (.lf 16354559 16773155)))) (.spT (.spC (.spT (.lf 9645578 9645578) (.lf 12408598 12408598)) (.spT (.lf 9507801 9745531) (.lf 12397093 12397093))) (.spC (.spT (.lf 15171617 15171617) (.lf 16346713 16762449)) (.spT (.lf 15161308 15161308) (.lf 16330772 16746509))))) (.spC (.spT (.lf 22090239 22090239) (.lf 27612690 27612690)) (.spT (.lf 22075499 22075499) (.lf 27602733 27602733)))) (.spT (.spC (.spT (.spC (.spT (.lf 9498489 9736671) (.lf 12385639 12385639)) (.spT (.lf 9489249 9727462) (.lf 12374234 12374234))) (.spC (.spT (.lf 15151047 15151047) (.lf 16320076 16738617)) (.spT (.lf 15140836 15140836) (.lf 16312096 16730636)))) (.spT (.spC (.spT (.lf 9475403 9713740) (.lf 12362879 12362879)) (.spT (.spC (.lf 9466172 9704540) (.lf 9466172 9704540)) (.lf 12351574 12351574))) (.spC (.spT (.lf 15130673 15130673) (.lf 16306893 16725314)) (.spT (.lf 15120558 15120558) (.lf 16290999 16709421))))) (.spC (.spT (.lf 22060948 22060948) (.lf 27592957 27592957)) (.spT (.lf 22046582 22046582) (.lf 27583360 27583360)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B0c_sub_71_p0 c4_B0c_sub_71_p1) c4_B0c_sub_71_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B0c_sub_71_p3 c4_B0c_sub_71_p4) c4_B0c_sub_71_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B0c_sub_71_p6 c4_B0c_sub_71_p7) c4_B0c_sub_71_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B0c_sub_71_p9 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0c_sub_71_p10 c4_B0c_sub_71_p11)) c4_B0c_sub_71_p12)))

private theorem c4_B0c_sub_72_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.lf 9446341 9685132) (.lf 12340317 12340317)) (.spT (.spC (.lf 9437143 9675965) (.lf 9437143 9675965)) (.lf 12329108 12329108))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15110492 15110492) (.lf 16288313 16706817)) (.spT (.lf 15100473 15100473) (.lf 16272407 16690910))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 9423350 9660961) (.lf 9423350 9660961)) (.lf 12317949 12317949)) (.spT (.spC (.lf 9414161 9651802) (.lf 9409565 9642609)) (.lf 12306837 12306837))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15090502 15090502) (.lf 16264492 16681491)) (.spT (.lf 15080578 15080578) (.lf 16256547 16673545))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22032401 22032401) (.lf 27573940 27573940)) (.spT (.lf 22018401 22018401) (.lf 27564695 27564695))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 9400371 9633836) (.spT (.lf 8823984 8823984) (.lf 9395779 9629244))) (.lf 12295773 12295773)) (.spT (.spC (.lf 9374768 9623366) (.spT (.lf 8811498 8811498) (.lf 9388501 9623366))) (.lf 12284756 12284756))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15070700 15070700) (.lf 16248609 16665776)) (.spT (.lf 15060870 15060870) (.lf 16240675 16657842))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8805272 8805272) (.lf 9379346 9614353)) (.spT (.lf 8799059 8799059) (.lf 9374773 9609779))) (.lf 12273787 12273787)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8792858 8792858) (.lf 9370179 9605237)) (.spT (.lf 8786669 8786669) (.lf 9361047 9596104))) (.lf 12262865 12262865)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15051086 15051086) (.lf 16232764 16649823)) (.spT (.lf 15041348 15041348) (.lf 16216920 16633979))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_72_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22004581 22004581) (.lf 27555622 27555622)) (.spT (.lf 21990938 21990938) (.lf 27546719 27546719))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_72 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9446341 9685132) (.lf 12340317 12340317)) (.spT (.spC (.lf 9437143 9675965) (.lf 9437143 9675965)) (.lf 12329108 12329108))) (.spC (.spT (.lf 15110492 15110492) (.lf 16288313 16706817)) (.spT (.lf 15100473 15100473) (.lf 16272407 16690910)))) (.spT (.spC (.spT (.spC (.lf 9423350 9660961) (.lf 9423350 9660961)) (.lf 12317949 12317949)) (.spT (.spC (.lf 9414161 9651802) (.lf 9409565 9642609)) (.lf 12306837 12306837))) (.spC (.spT (.lf 15090502 15090502) (.lf 16264492 16681491)) (.spT (.lf 15080578 15080578) (.lf 16256547 16673545))))) (.spC (.spT (.lf 22032401 22032401) (.lf 27573940 27573940)) (.spT (.lf 22018401 22018401) (.lf 27564695 27564695)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 9400371 9633836) (.spT (.lf 8823984 8823984) (.lf 9395779 9629244))) (.lf 12295773 12295773)) (.spT (.spC (.lf 9374768 9623366) (.spT (.lf 8811498 8811498) (.lf 9388501 9623366))) (.lf 12284756 12284756))) (.spC (.spT (.lf 15070700 15070700) (.lf 16248609 16665776)) (.spT (.lf 15060870 15060870) (.lf 16240675 16657842)))) (.spT (.spC (.spT (.spC (.spT (.lf 8805272 8805272) (.lf 9379346 9614353)) (.spT (.lf 8799059 8799059) (.lf 9374773 9609779))) (.lf 12273787 12273787)) (.spT (.spC (.spT (.lf 8792858 8792858) (.lf 9370179 9605237)) (.spT (.lf 8786669 8786669) (.lf 9361047 9596104))) (.lf 12262865 12262865))) (.spC (.spT (.lf 15051086 15051086) (.lf 16232764 16649823)) (.spT (.lf 15041348 15041348) (.lf 16216920 16633979))))) (.spC (.spT (.lf 22004581 22004581) (.lf 27555622 27555622)) (.spT (.lf 21990938 21990938) (.lf 27546719 27546719))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0c_sub_72_p0 c4_B0c_sub_72_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0c_sub_72_p2 c4_B0c_sub_72_p3)) c4_B0c_sub_72_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0c_sub_72_p5 c4_B0c_sub_72_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212531133600484712263052165120, 0, true⟩) (by decide +kernel) c4_B0c_sub_72_p7 c4_B0c_sub_72_p8) c4_B0c_sub_72_p9)) c4_B0c_sub_72_p10))

private theorem c4_B0c_sub_73_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8780491 8780491) (.lf 9357838 9593265)) (.spT (.lf 8774326 8774326) (.lf 9348704 9584131))) (.lf 12251990 12251990)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8768172 8768172) (.lf 9342788 9578924)) (.spT (.lf 8762030 8762030) (.lf 9338230 9574367))) (.lf 12241160 12241160)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15031656 15031656) (.lf 16216916 16630141)) (.spT (.lf 15022009 15022009) (.lf 16201102 16614328))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8755900 8755900) (.lf 9330442 9566057)) (.spT (.lf 8749782 8749782) (.lf 9325886 9561501))) (.lf 12230377 12230377)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8743675 8743675) (.lf 9319976 9555631)) (.spT (.lf 8737581 8737581) (.lf 9315430 9551085))) (.lf 12219640 12219640)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15012408 15012408) (.lf 16193149 16606267)) (.spT (.lf 15002851 15002851) (.lf 16185254 16598371))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21977470 21977470) (.lf 27537985 27537985)) (.spT (.lf 21964175 21964175) (.lf 27529417 27529417))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8731497 8731497) (.lf 9306036 9538242)) (.spT (.lf 8725426 8725426) (.lf 9301494 9533700))) (.lf 12208949 12208949)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8719366 8719366) (.lf 9296974 9531727)) (.spT (.lf 8713317 8713317) (.lf 9292437 9527190))) (.lf 12198303 12198303)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14993340 14993340) (.lf 16177362 16590635)) (.spT (.lf 14983873 14983873) (.lf 16169475 16582747))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8707280 8707280) (.lf 9287860 9520241)) (.spT (.lf 8701255 8701255) (.lf 9278794 9511175))) (.lf 12187702 12187702)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8695241 8695241) (.lf 9274283 9506698)) (.spT (.lf 8689238 8689238) (.lf 9269755 9502169))) (.lf 12177145 12177145)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14974450 14974450) (.lf 16161506 16574671)) (.spT (.lf 14965071 14965071) (.lf 16153630 16566795))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_73_p13 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21951052 21951052) (.lf 27521013 27521013)) (.spT (.lf 21938098 21938098) (.lf 27512772 27512772))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_73 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8780491 8780491) (.lf 9357838 9593265)) (.spT (.lf 8774326 8774326) (.lf 9348704 9584131))) (.lf 12251990 12251990)) (.spT (.spC (.spT (.lf 8768172 8768172) (.lf 9342788 9578924)) (.spT (.lf 8762030 8762030) (.lf 9338230 9574367))) (.lf 12241160 12241160))) (.spC (.spT (.lf 15031656 15031656) (.lf 16216916 16630141)) (.spT (.lf 15022009 15022009) (.lf 16201102 16614328)))) (.spT (.spC (.spT (.spC (.spT (.lf 8755900 8755900) (.lf 9330442 9566057)) (.spT (.lf 8749782 8749782) (.lf 9325886 9561501))) (.lf 12230377 12230377)) (.spT (.spC (.spT (.lf 8743675 8743675) (.lf 9319976 9555631)) (.spT (.lf 8737581 8737581) (.lf 9315430 9551085))) (.lf 12219640 12219640))) (.spC (.spT (.lf 15012408 15012408) (.lf 16193149 16606267)) (.spT (.lf 15002851 15002851) (.lf 16185254 16598371))))) (.spC (.spT (.lf 21977470 21977470) (.lf 27537985 27537985)) (.spT (.lf 21964175 21964175) (.lf 27529417 27529417)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8731497 8731497) (.lf 9306036 9538242)) (.spT (.lf 8725426 8725426) (.lf 9301494 9533700))) (.lf 12208949 12208949)) (.spT (.spC (.spT (.lf 8719366 8719366) (.lf 9296974 9531727)) (.spT (.lf 8713317 8713317) (.lf 9292437 9527190))) (.lf 12198303 12198303))) (.spC (.spT (.lf 14993340 14993340) (.lf 16177362 16590635)) (.spT (.lf 14983873 14983873) (.lf 16169475 16582747)))) (.spT (.spC (.spT (.spC (.spT (.lf 8707280 8707280) (.lf 9287860 9520241)) (.spT (.lf 8701255 8701255) (.lf 9278794 9511175))) (.lf 12187702 12187702)) (.spT (.spC (.spT (.lf 8695241 8695241) (.lf 9274283 9506698)) (.spT (.lf 8689238 8689238) (.lf 9269755 9502169))) (.lf 12177145 12177145))) (.spC (.spT (.lf 14974450 14974450) (.lf 16161506 16574671)) (.spT (.lf 14965071 14965071) (.lf 16153630 16566795))))) (.spC (.spT (.lf 21951052 21951052) (.lf 27521013 27521013)) (.spT (.lf 21938098 21938098) (.lf 27512772 27512772))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212550476413598546329847463936, 0, true⟩) (by decide +kernel) c4_B0c_sub_73_p0 c4_B0c_sub_73_p1) c4_B0c_sub_73_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212569819226712380396642762752, 0, true⟩) (by decide +kernel) c4_B0c_sub_73_p3 c4_B0c_sub_73_p4) c4_B0c_sub_73_p5)) c4_B0c_sub_73_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212589162039826214463438061568, 0, true⟩) (by decide +kernel) c4_B0c_sub_73_p7 c4_B0c_sub_73_p8) c4_B0c_sub_73_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212608504852940048530233360384, 0, true⟩) (by decide +kernel) c4_B0c_sub_73_p10 c4_B0c_sub_73_p11) c4_B0c_sub_73_p12)) c4_B0c_sub_73_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9775445 9775445) (.lf 12526466 12526466)) (.spT (.lf 9762218 9762218) (.lf 12514444 12514444))) (.spC (.spT (.lf 15277487 15277487) (.lf 16441912 16855082)) (.spT (.lf 15266669 15266669) (.lf 16433888 16847057)))) (.spT (.spC (.spT (.lf 9749046 9749046) (.lf 12502474 12502474)) (.spT (.lf 9735927 9735927) (.lf 12490558 12490558))) (.spC (.spT (.lf 15255902 15255902) (.lf 16423101 16840254)) (.spT (.lf 15245188 15245188) (.lf 16415106 16832259))))) (.spC (.spT (.lf 22151130 22151130) (.lf 27654376 27654376)) (.spT (.lf 22135613 22135613) (.lf 27643671 27643671)))) (.spT (.spC (.spT (.spC (.spT (.lf 9722862 9722862) (.lf 12478694 12478694)) (.spT (.lf 9709850 9709850) (.lf 12466882 12466882))) (.spC (.spT (.lf 15234526 15234526) (.lf 16404583 16821801)) (.spT (.lf 15223914 15223914) (.lf 16388563 16805781)))) (.spT (.spC (.spT (.lf 9696891 9696891) (.lf 12455123 12455123)) (.spT (.lf 9683985 9683985) (.lf 12443415 12443415))) (.spC (.spT (.lf 15213354 15213354) (.lf 16380588 16797696)) (.spT (.lf 15202845 15202845) (.lf 16372590 16789698))))) (.spC (.spT (.lf 22120293 22120293) (.lf 27633157 27633157)) (.spT (.lf 22105169 22105169) (.lf 27622831 27622831))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9671131 9671131) (.lf 12431758 12431758)) (.spT (.lf 9658329 9658329) (.lf 12420153 12420153))) (.spC (.spT (.lf 15192385 15192385) (.lf 16362544 16781141)) (.spT (.lf 15181976 15181976) (.lf 16354559 16773155)))) (.spT (.spC (.spT (.lf 9645578 9645578) (.lf 12408598 12408598)) (.spT (.lf 9507801 9745531) (.lf 12397093 12397093))) (.spC (.spT (.lf 15171617 15171617) (.lf 16346713 16762449)) (.spT (.lf 15161308 15161308) (.lf 16330772 16746509))))) (.spC (.spT (.lf 22090239 22090239) (.lf 27612690 27612690)) (.spT (.lf 22075499 22075499) (.lf 27602733 27602733)))) (.spT (.spC (.spT (.spC (.spT (.lf 9498489 9736671) (.lf 12385639 12385639)) (.spT (.lf 9489249 9727462) (.lf 12374234 12374234))) (.spC (.spT (.lf 15151047 15151047) (.lf 16320076 16738617)) (.spT (.lf 15140836 15140836) (.lf 16312096 16730636)))) (.spT (.spC (.spT (.lf 9475403 9713740) (.lf 12362879 12362879)) (.spT (.spC (.lf 9466172 9704540) (.lf 9466172 9704540)) (.lf 12351574 12351574))) (.spC (.spT (.lf 15130673 15130673) (.lf 16306893 16725314)) (.spT (.lf 15120558 15120558) (.lf 16290999 16709421))))) (.spC (.spT (.lf 22060948 22060948) (.lf 27592957 27592957)) (.spT (.lf 22046582 22046582) (.lf 27583360 27583360)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9446341 9685132) (.lf 12340317 12340317)) (.spT (.spC (.lf 9437143 9675965) (.lf 9437143 9675965)) (.lf 12329108 12329108))) (.spC (.spT (.lf 15110492 15110492) (.lf 16288313 16706817)) (.spT (.lf 15100473 15100473) (.lf 16272407 16690910)))) (.spT (.spC (.spT (.spC (.lf 9423350 9660961) (.lf 9423350 9660961)) (.lf 12317949 12317949)) (.spT (.spC (.lf 9414161 9651802) (.lf 9409565 9642609)) (.lf 12306837 12306837))) (.spC (.spT (.lf 15090502 15090502) (.lf 16264492 16681491)) (.spT (.lf 15080578 15080578) (.lf 16256547 16673545))))) (.spC (.spT (.lf 22032401 22032401) (.lf 27573940 27573940)) (.spT (.lf 22018401 22018401) (.lf 27564695 27564695)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 9400371 9633836) (.spT (.lf 8823984 8823984) (.lf 9395779 9629244))) (.lf 12295773 12295773)) (.spT (.spC (.lf 9374768 9623366) (.spT (.lf 8811498 8811498) (.lf 9388501 9623366))) (.lf 12284756 12284756))) (.spC (.spT (.lf 15070700 15070700) (.lf 16248609 16665776)) (.spT (.lf 15060870 15060870) (.lf 16240675 16657842)))) (.spT (.spC (.spT (.spC (.spT (.lf 8805272 8805272) (.lf 9379346 9614353)) (.spT (.lf 8799059 8799059) (.lf 9374773 9609779))) (.lf 12273787 12273787)) (.spT (.spC (.spT (.lf 8792858 8792858) (.lf 9370179 9605237)) (.spT (.lf 8786669 8786669) (.lf 9361047 9596104))) (.lf 12262865 12262865))) (.spC (.spT (.lf 15051086 15051086) (.lf 16232764 16649823)) (.spT (.lf 15041348 15041348) (.lf 16216920 16633979))))) (.spC (.spT (.lf 22004581 22004581) (.lf 27555622 27555622)) (.spT (.lf 21990938 21990938) (.lf 27546719 27546719))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8780491 8780491) (.lf 9357838 9593265)) (.spT (.lf 8774326 8774326) (.lf 9348704 9584131))) (.lf 12251990 12251990)) (.spT (.spC (.spT (.lf 8768172 8768172) (.lf 9342788 9578924)) (.spT (.lf 8762030 8762030) (.lf 9338230 9574367))) (.lf 12241160 12241160))) (.spC (.spT (.lf 15031656 15031656) (.lf 16216916 16630141)) (.spT (.lf 15022009 15022009) (.lf 16201102 16614328)))) (.spT (.spC (.spT (.spC (.spT (.lf 8755900 8755900) (.lf 9330442 9566057)) (.spT (.lf 8749782 8749782) (.lf 9325886 9561501))) (.lf 12230377 12230377)) (.spT (.spC (.spT (.lf 8743675 8743675) (.lf 9319976 9555631)) (.spT (.lf 8737581 8737581) (.lf 9315430 9551085))) (.lf 12219640 12219640))) (.spC (.spT (.lf 15012408 15012408) (.lf 16193149 16606267)) (.spT (.lf 15002851 15002851) (.lf 16185254 16598371))))) (.spC (.spT (.lf 21977470 21977470) (.lf 27537985 27537985)) (.spT (.lf 21964175 21964175) (.lf 27529417 27529417)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8731497 8731497) (.lf 9306036 9538242)) (.spT (.lf 8725426 8725426) (.lf 9301494 9533700))) (.lf 12208949 12208949)) (.spT (.spC (.spT (.lf 8719366 8719366) (.lf 9296974 9531727)) (.spT (.lf 8713317 8713317) (.lf 9292437 9527190))) (.lf 12198303 12198303))) (.spC (.spT (.lf 14993340 14993340) (.lf 16177362 16590635)) (.spT (.lf 14983873 14983873) (.lf 16169475 16582747)))) (.spT (.spC (.spT (.spC (.spT (.lf 8707280 8707280) (.lf 9287860 9520241)) (.spT (.lf 8701255 8701255) (.lf 9278794 9511175))) (.lf 12187702 12187702)) (.spT (.spC (.spT (.lf 8695241 8695241) (.lf 9274283 9506698)) (.spT (.lf 8689238 8689238) (.lf 9269755 9502169))) (.lf 12177145 12177145))) (.spC (.spT (.lf 14974450 14974450) (.lf 16161506 16574671)) (.spT (.lf 14965071 14965071) (.lf 16153630 16566795))))) (.spC (.spT (.lf 21951052 21951052) (.lf 27521013 27521013)) (.spT (.lf 21938098 21938098) (.lf 27512772 27512772))))) = true) :=
  ⟨c4_B0c_sub_71, c4_B0c_sub_72, c4_B0c_sub_73⟩
