-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P11_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:51.880475+00:00
-- url     : https://prove2.me/submissions/ebdd6bb4-5b5c-48c5-abad-e510359c94d6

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_192_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14827044 14827044) (.lf 16071757 16136051)) (.spT (.lf 14824915 14824915) (.lf 16071757 16136051))) (.lf 21308746 21308746)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14822809 14822809) (.lf 16071753 16136052)) (.spT (.lf 14820726 14820726) (.lf 16063909 16128209))) (.lf 21302692 21302692)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26494961 26494961) (.lf 28989345 29115589)) (.spT (.lf 26487434 26487434) (.lf 28989345 29101434))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14818666 14818666) (.lf 16063913 16129485)) (.spT (.lf 14816629 14816629) (.lf 16063913 16121641))) (.lf 21296771 21296771)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14814615 14814615) (.lf 16063909 16120383)) (.spT (.lf 14812624 14812624) (.lf 16063909 16120383))) (.lf 21290982 21290982)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26480072 26480072) (.lf 28975197 29097360)) (.spT (.lf 26472875 26472875) (.lf 28975197 29083212))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14810657 14810657) (.lf 16056073 16112275)) (.spT (.lf 14808712 14808712) (.lf 16056073 16112275))) (.lf 21285326 21285326)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14806790 14806790) (.lf 16056073 16112275)) (.spT (.lf 14804891 14804891) (.lf 16056073 16112275))) (.lf 21279801 21279801)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26465841 26465841) (.lf 28961056 29075647)) (.spT (.lf 26458972 26458972) (.lf 28961056 29061506))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14803015 14803015) (.lf 16048233 16104448)) (.spT (.lf 14801162 14801162) (.lf 16048233 16104448))) (.lf 21274409 21274409)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14799331 14799331) (.lf 16048230 16104448)) (.spT (.lf 14797524 14797524) (.lf 16048230 16096616))) (.lf 21269147 21269147)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_192_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26452267 26452267) (.lf 28946915 29057429)) (.spT (.lf 26445725 26445725) (.lf 28946915 29043295))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_192 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14827044 14827044) (.lf 16071757 16136051)) (.spT (.lf 14824915 14824915) (.lf 16071757 16136051))) (.lf 21308746 21308746)) (.spT (.spC (.spT (.lf 14822809 14822809) (.lf 16071753 16136052)) (.spT (.lf 14820726 14820726) (.lf 16063909 16128209))) (.lf 21302692 21302692))) (.spC (.spT (.lf 26494961 26494961) (.lf 28989345 29115589)) (.spT (.lf 26487434 26487434) (.lf 28989345 29101434)))) (.spT (.spC (.spT (.spC (.spT (.lf 14818666 14818666) (.lf 16063913 16129485)) (.spT (.lf 14816629 14816629) (.lf 16063913 16121641))) (.lf 21296771 21296771)) (.spT (.spC (.spT (.lf 14814615 14814615) (.lf 16063909 16120383)) (.spT (.lf 14812624 14812624) (.lf 16063909 16120383))) (.lf 21290982 21290982))) (.spC (.spT (.lf 26480072 26480072) (.lf 28975197 29097360)) (.spT (.lf 26472875 26472875) (.lf 28975197 29083212))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14810657 14810657) (.lf 16056073 16112275)) (.spT (.lf 14808712 14808712) (.lf 16056073 16112275))) (.lf 21285326 21285326)) (.spT (.spC (.spT (.lf 14806790 14806790) (.lf 16056073 16112275)) (.spT (.lf 14804891 14804891) (.lf 16056073 16112275))) (.lf 21279801 21279801))) (.spC (.spT (.lf 26465841 26465841) (.lf 28961056 29075647)) (.spT (.lf 26458972 26458972) (.lf 28961056 29061506)))) (.spT (.spC (.spT (.spC (.spT (.lf 14803015 14803015) (.lf 16048233 16104448)) (.spT (.lf 14801162 14801162) (.lf 16048233 16104448))) (.lf 21274409 21274409)) (.spT (.spC (.spT (.lf 14799331 14799331) (.lf 16048230 16104448)) (.spT (.lf 14797524 14797524) (.lf 16048230 16096616))) (.lf 21269147 21269147))) (.spC (.spT (.lf 26452267 26452267) (.lf 28946915 29057429)) (.spT (.lf 26445725 26445725) (.lf 28946915 29043295)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩) (by decide +kernel) c4_B0d_sub_192_p0 c4_B0d_sub_192_p1) c4_B0d_sub_192_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩) (by decide +kernel) c4_B0d_sub_192_p3 c4_B0d_sub_192_p4) c4_B0d_sub_192_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩) (by decide +kernel) c4_B0d_sub_192_p6 c4_B0d_sub_192_p7) c4_B0d_sub_192_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩) (by decide +kernel) c4_B0d_sub_192_p9 c4_B0d_sub_192_p10) c4_B0d_sub_192_p11)))

private theorem c4_B0d_sub_193_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14795739 14795739) (.lf 16040394 16094076)) (.spT (.lf 14793977 14793977) (.lf 16040394 16094076))) (.lf 21264017 21264017)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14792238 14792238) (.lf 16040394 16095337)) (.spT (.lf 14790522 14790522) (.lf 16040394 16087505))) (.lf 21259018 21259018)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26439347 26439347) (.lf 28946901 29043251)) (.spT (.lf 26433131 26433131) (.lf 28932773 29029124))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14788828 14788828) (.lf 16040390 16086253)) (.spT (.lf 14787158 14787158) (.lf 16040390 16086253))) (.lf 21254150 21254150)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14785509 14785509) (.lf 16032561 16084988)) (.spT (.lf 14783884 14783884) (.lf 16032561 16084988))) (.lf 21249412 21249412)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26427078 26427078) (.lf 28932773 29031641)) (.spT (.lf 26421187 26421187) (.lf 28932773 29017514))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14782281 14782281) (.lf 16032554 16077161)) (.spT (.lf 14780701 14780701) (.lf 16032554 16077161))) (.lf 21244805 21244805)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14779144 14779144) (.lf 16032550 16077161)) (.spT (.lf 14777609 14777609) (.lf 16032550 16077161))) (.lf 21240328 21240328)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26415459 26415459) (.lf 28918632 29003366)) (.spT (.lf 26409892 26409892) (.lf 28918632 29003366))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14776097 14776097) (.lf 16024729 16069349)) (.spT (.lf 14774607 14774607) (.lf 16024729 16069349))) (.lf 21235981 21235981)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14773140 14773140) (.lf 16024725 16069349)) (.spT (.lf 14771695 14771695) (.lf 16024725 16069349))) (.lf 21231764 21231764)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_193_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26404487 26404487) (.lf 28904519 28989245)) (.spT (.lf 26399244 26399244) (.lf 28904519 28989245))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_193 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14795739 14795739) (.lf 16040394 16094076)) (.spT (.lf 14793977 14793977) (.lf 16040394 16094076))) (.lf 21264017 21264017)) (.spT (.spC (.spT (.lf 14792238 14792238) (.lf 16040394 16095337)) (.spT (.lf 14790522 14790522) (.lf 16040394 16087505))) (.lf 21259018 21259018))) (.spC (.spT (.lf 26439347 26439347) (.lf 28946901 29043251)) (.spT (.lf 26433131 26433131) (.lf 28932773 29029124)))) (.spT (.spC (.spT (.spC (.spT (.lf 14788828 14788828) (.lf 16040390 16086253)) (.spT (.lf 14787158 14787158) (.lf 16040390 16086253))) (.lf 21254150 21254150)) (.spT (.spC (.spT (.lf 14785509 14785509) (.lf 16032561 16084988)) (.spT (.lf 14783884 14783884) (.lf 16032561 16084988))) (.lf 21249412 21249412))) (.spC (.spT (.lf 26427078 26427078) (.lf 28932773 29031641)) (.spT (.lf 26421187 26421187) (.lf 28932773 29017514))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14782281 14782281) (.lf 16032554 16077161)) (.spT (.lf 14780701 14780701) (.lf 16032554 16077161))) (.lf 21244805 21244805)) (.spT (.spC (.spT (.lf 14779144 14779144) (.lf 16032550 16077161)) (.spT (.lf 14777609 14777609) (.lf 16032550 16077161))) (.lf 21240328 21240328))) (.spC (.spT (.lf 26415459 26415459) (.lf 28918632 29003366)) (.spT (.lf 26409892 26409892) (.lf 28918632 29003366)))) (.spT (.spC (.spT (.spC (.spT (.lf 14776097 14776097) (.lf 16024729 16069349)) (.spT (.lf 14774607 14774607) (.lf 16024729 16069349))) (.lf 21235981 21235981)) (.spT (.spC (.spT (.lf 14773140 14773140) (.lf 16024725 16069349)) (.spT (.lf 14771695 14771695) (.lf 16024725 16069349))) (.lf 21231764 21231764))) (.spC (.spT (.lf 26404487 26404487) (.lf 28904519 28989245)) (.spT (.lf 26399244 26399244) (.lf 28904519 28989245)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩) (by decide +kernel) c4_B0d_sub_193_p0 c4_B0d_sub_193_p1) c4_B0d_sub_193_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩) (by decide +kernel) c4_B0d_sub_193_p3 c4_B0d_sub_193_p4) c4_B0d_sub_193_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩) (by decide +kernel) c4_B0d_sub_193_p6 c4_B0d_sub_193_p7) c4_B0d_sub_193_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩) (by decide +kernel) c4_B0d_sub_193_p9 c4_B0d_sub_193_p10) c4_B0d_sub_193_p11)))

private theorem c4_B0d_sub_194_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14770273 14770273) (.lf 16024775 16066986)) (.spT (.lf 14768874 14768874) (.lf 16016954 16059165))) (.lf 21227677 21227677)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14767497 14767497) (.lf 16016954 16059165)) (.spT (.lf 14766143 14766143) (.lf 16016954 16059165))) (.lf 21223719 21223719)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26394161 26394161) (.lf 28904608 28977837)) (.spT (.lf 26389240 26389240) (.lf 28904608 28977837))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14764811 14764811) (.lf 16016958 16057914)) (.spT (.lf 14763501 14763501) (.lf 16016958 16057914))) (.lf 21219890 21219890)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14762214 14762214) (.lf 16016958 16057914)) (.spT (.lf 14760950 14760950) (.lf 16016958 16050093))) (.lf 21216190 21216190)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26384479 26384479) (.lf 28890501 28963724)) (.spT (.lf 26379880 26379880) (.lf 28890501 28963724))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14759708 14759708) (.lf 16016958 16050106)) (.spT (.lf 14758488 14758488) (.lf 16009141 16050106))) (.lf 21212620 21212620)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14757291 14757291) (.lf 16009141 16050106)) (.spT (.lf 14756116 14756116) (.lf 16009141 16042289))) (.lf 21209178 21209178)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26375440 26375440) (.lf 28890501 28949617)) (.spT (.lf 26371161 26371161) (.lf 28876402 28949617))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14754963 14754963) (.lf 16009141 16039777)) (.spT (.lf 14753833 14753833) (.lf 16009141 16039777))) (.lf 21205865 21205865)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14752725 14752725) (.lf 16009137 16039777)) (.spT (.lf 14751640 14751640) (.lf 16009137 16039777))) (.lf 21202681 21202681)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_194_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26367041 26367041) (.lf 28876402 28938030)) (.spT (.lf 26363082 26363082) (.lf 28876402 28938030))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_194 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14770273 14770273) (.lf 16024775 16066986)) (.spT (.lf 14768874 14768874) (.lf 16016954 16059165))) (.lf 21227677 21227677)) (.spT (.spC (.spT (.lf 14767497 14767497) (.lf 16016954 16059165)) (.spT (.lf 14766143 14766143) (.lf 16016954 16059165))) (.lf 21223719 21223719))) (.spC (.spT (.lf 26394161 26394161) (.lf 28904608 28977837)) (.spT (.lf 26389240 26389240) (.lf 28904608 28977837)))) (.spT (.spC (.spT (.spC (.spT (.lf 14764811 14764811) (.lf 16016958 16057914)) (.spT (.lf 14763501 14763501) (.lf 16016958 16057914))) (.lf 21219890 21219890)) (.spT (.spC (.spT (.lf 14762214 14762214) (.lf 16016958 16057914)) (.spT (.lf 14760950 14760950) (.lf 16016958 16050093))) (.lf 21216190 21216190))) (.spC (.spT (.lf 26384479 26384479) (.lf 28890501 28963724)) (.spT (.lf 26379880 26379880) (.lf 28890501 28963724))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14759708 14759708) (.lf 16016958 16050106)) (.spT (.lf 14758488 14758488) (.lf 16009141 16050106))) (.lf 21212620 21212620)) (.spT (.spC (.spT (.lf 14757291 14757291) (.lf 16009141 16050106)) (.spT (.lf 14756116 14756116) (.lf 16009141 16042289))) (.lf 21209178 21209178))) (.spC (.spT (.lf 26375440 26375440) (.lf 28890501 28949617)) (.spT (.lf 26371161 26371161) (.lf 28876402 28949617)))) (.spT (.spC (.spT (.spC (.spT (.lf 14754963 14754963) (.lf 16009141 16039777)) (.spT (.lf 14753833 14753833) (.lf 16009141 16039777))) (.lf 21205865 21205865)) (.spT (.spC (.spT (.lf 14752725 14752725) (.lf 16009137 16039777)) (.spT (.lf 14751640 14751640) (.lf 16009137 16039777))) (.lf 21202681 21202681))) (.spC (.spT (.lf 26367041 26367041) (.lf 28876402 28938030)) (.spT (.lf 26363082 26363082) (.lf 28876402 28938030)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩) (by decide +kernel) c4_B0d_sub_194_p0 c4_B0d_sub_194_p1) c4_B0d_sub_194_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩) (by decide +kernel) c4_B0d_sub_194_p3 c4_B0d_sub_194_p4) c4_B0d_sub_194_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩) (by decide +kernel) c4_B0d_sub_194_p6 c4_B0d_sub_194_p7) c4_B0d_sub_194_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩) (by decide +kernel) c4_B0d_sub_194_p9 c4_B0d_sub_194_p10) c4_B0d_sub_194_p11)))

private theorem c4_B0d_sub_195_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14750577 14750577) (.lf 16009137 16039775)) (.spT (.lf 14749536 14749536) (.lf 16009137 16039775))) (.lf 21199625 21199625)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14748517 14748517) (.lf 16001324 16031962)) (.spT (.lf 14747521 14747521) (.lf 16001324 16031962))) (.lf 21196697 21196697)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26359282 26359282) (.lf 28876395 28938010)) (.spT (.lf 26355642 26355642) (.lf 28876395 28923917))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14746547 14746547) (.lf 16001324 16030704)) (.spT (.lf 14745595 14745595) (.lf 16001324 16030704))) (.lf 21193898 21193898)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14744666 14744666) (.lf 16001324 16030704)) (.spT (.lf 14743759 14743759) (.lf 16001324 16030704))) (.lf 21191226 21191226)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26352161 26352161) (.lf 28862302 28923917)) (.spT (.lf 26348839 26348839) (.lf 28862302 28909824))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14742874 14742874) (.lf 16001324 16028193)) (.spT (.lf 14742012 14742012) (.lf 16001324 16028193))) (.lf 21188683 21188683)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14741171 14741171) (.lf 16001320 16028190)) (.spT (.lf 14740353 14740353) (.lf 16001320 16020380))) (.lf 21186267 21186267)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26345677 26345677) (.lf 28862302 28912335)) (.spT (.lf 26342673 26342673) (.lf 28862302 28912335))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14739557 14739557) (.lf 16001320 16020380)) (.spT (.lf 14738783 14738783) (.lf 16001320 16020380))) (.lf 21183979 21183979)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14738032 14738032) (.lf 16001320 16020380)) (.spT (.lf 14737302 14737302) (.lf 16001320 16020380))) (.lf 21181819 21181819)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_195_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26339828 26339828) (.lf 28862302 28898242)) (.spT (.lf 26337142 26337142) (.lf 28862302 28898242))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_195 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14750577 14750577) (.lf 16009137 16039775)) (.spT (.lf 14749536 14749536) (.lf 16009137 16039775))) (.lf 21199625 21199625)) (.spT (.spC (.spT (.lf 14748517 14748517) (.lf 16001324 16031962)) (.spT (.lf 14747521 14747521) (.lf 16001324 16031962))) (.lf 21196697 21196697))) (.spC (.spT (.lf 26359282 26359282) (.lf 28876395 28938010)) (.spT (.lf 26355642 26355642) (.lf 28876395 28923917)))) (.spT (.spC (.spT (.spC (.spT (.lf 14746547 14746547) (.lf 16001324 16030704)) (.spT (.lf 14745595 14745595) (.lf 16001324 16030704))) (.lf 21193898 21193898)) (.spT (.spC (.spT (.lf 14744666 14744666) (.lf 16001324 16030704)) (.spT (.lf 14743759 14743759) (.lf 16001324 16030704))) (.lf 21191226 21191226))) (.spC (.spT (.lf 26352161 26352161) (.lf 28862302 28923917)) (.spT (.lf 26348839 26348839) (.lf 28862302 28909824))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14742874 14742874) (.lf 16001324 16028193)) (.spT (.lf 14742012 14742012) (.lf 16001324 16028193))) (.lf 21188683 21188683)) (.spT (.spC (.spT (.lf 14741171 14741171) (.lf 16001320 16028190)) (.spT (.lf 14740353 14740353) (.lf 16001320 16020380))) (.lf 21186267 21186267))) (.spC (.spT (.lf 26345677 26345677) (.lf 28862302 28912335)) (.spT (.lf 26342673 26342673) (.lf 28862302 28912335)))) (.spT (.spC (.spT (.spC (.spT (.lf 14739557 14739557) (.lf 16001320 16020380)) (.spT (.lf 14738783 14738783) (.lf 16001320 16020380))) (.lf 21183979 21183979)) (.spT (.spC (.spT (.lf 14738032 14738032) (.lf 16001320 16020380)) (.spT (.lf 14737302 14737302) (.lf 16001320 16020380))) (.lf 21181819 21181819))) (.spC (.spT (.lf 26339828 26339828) (.lf 28862302 28898242)) (.spT (.lf 26337142 26337142) (.lf 28862302 28898242)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩) (by decide +kernel) c4_B0d_sub_195_p0 c4_B0d_sub_195_p1) c4_B0d_sub_195_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩) (by decide +kernel) c4_B0d_sub_195_p3 c4_B0d_sub_195_p4) c4_B0d_sub_195_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩) (by decide +kernel) c4_B0d_sub_195_p6 c4_B0d_sub_195_p7) c4_B0d_sub_195_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩) (by decide +kernel) c4_B0d_sub_195_p9 c4_B0d_sub_195_p10) c4_B0d_sub_195_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14827044 14827044) (.lf 16071757 16136051)) (.spT (.lf 14824915 14824915) (.lf 16071757 16136051))) (.lf 21308746 21308746)) (.spT (.spC (.spT (.lf 14822809 14822809) (.lf 16071753 16136052)) (.spT (.lf 14820726 14820726) (.lf 16063909 16128209))) (.lf 21302692 21302692))) (.spC (.spT (.lf 26494961 26494961) (.lf 28989345 29115589)) (.spT (.lf 26487434 26487434) (.lf 28989345 29101434)))) (.spT (.spC (.spT (.spC (.spT (.lf 14818666 14818666) (.lf 16063913 16129485)) (.spT (.lf 14816629 14816629) (.lf 16063913 16121641))) (.lf 21296771 21296771)) (.spT (.spC (.spT (.lf 14814615 14814615) (.lf 16063909 16120383)) (.spT (.lf 14812624 14812624) (.lf 16063909 16120383))) (.lf 21290982 21290982))) (.spC (.spT (.lf 26480072 26480072) (.lf 28975197 29097360)) (.spT (.lf 26472875 26472875) (.lf 28975197 29083212))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14810657 14810657) (.lf 16056073 16112275)) (.spT (.lf 14808712 14808712) (.lf 16056073 16112275))) (.lf 21285326 21285326)) (.spT (.spC (.spT (.lf 14806790 14806790) (.lf 16056073 16112275)) (.spT (.lf 14804891 14804891) (.lf 16056073 16112275))) (.lf 21279801 21279801))) (.spC (.spT (.lf 26465841 26465841) (.lf 28961056 29075647)) (.spT (.lf 26458972 26458972) (.lf 28961056 29061506)))) (.spT (.spC (.spT (.spC (.spT (.lf 14803015 14803015) (.lf 16048233 16104448)) (.spT (.lf 14801162 14801162) (.lf 16048233 16104448))) (.lf 21274409 21274409)) (.spT (.spC (.spT (.lf 14799331 14799331) (.lf 16048230 16104448)) (.spT (.lf 14797524 14797524) (.lf 16048230 16096616))) (.lf 21269147 21269147))) (.spC (.spT (.lf 26452267 26452267) (.lf 28946915 29057429)) (.spT (.lf 26445725 26445725) (.lf 28946915 29043295)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14795739 14795739) (.lf 16040394 16094076)) (.spT (.lf 14793977 14793977) (.lf 16040394 16094076))) (.lf 21264017 21264017)) (.spT (.spC (.spT (.lf 14792238 14792238) (.lf 16040394 16095337)) (.spT (.lf 14790522 14790522) (.lf 16040394 16087505))) (.lf 21259018 21259018))) (.spC (.spT (.lf 26439347 26439347) (.lf 28946901 29043251)) (.spT (.lf 26433131 26433131) (.lf 28932773 29029124)))) (.spT (.spC (.spT (.spC (.spT (.lf 14788828 14788828) (.lf 16040390 16086253)) (.spT (.lf 14787158 14787158) (.lf 16040390 16086253))) (.lf 21254150 21254150)) (.spT (.spC (.spT (.lf 14785509 14785509) (.lf 16032561 16084988)) (.spT (.lf 14783884 14783884) (.lf 16032561 16084988))) (.lf 21249412 21249412))) (.spC (.spT (.lf 26427078 26427078) (.lf 28932773 29031641)) (.spT (.lf 26421187 26421187) (.lf 28932773 29017514))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14782281 14782281) (.lf 16032554 16077161)) (.spT (.lf 14780701 14780701) (.lf 16032554 16077161))) (.lf 21244805 21244805)) (.spT (.spC (.spT (.lf 14779144 14779144) (.lf 16032550 16077161)) (.spT (.lf 14777609 14777609) (.lf 16032550 16077161))) (.lf 21240328 21240328))) (.spC (.spT (.lf 26415459 26415459) (.lf 28918632 29003366)) (.spT (.lf 26409892 26409892) (.lf 28918632 29003366)))) (.spT (.spC (.spT (.spC (.spT (.lf 14776097 14776097) (.lf 16024729 16069349)) (.spT (.lf 14774607 14774607) (.lf 16024729 16069349))) (.lf 21235981 21235981)) (.spT (.spC (.spT (.lf 14773140 14773140) (.lf 16024725 16069349)) (.spT (.lf 14771695 14771695) (.lf 16024725 16069349))) (.lf 21231764 21231764))) (.spC (.spT (.lf 26404487 26404487) (.lf 28904519 28989245)) (.spT (.lf 26399244 26399244) (.lf 28904519 28989245)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14770273 14770273) (.lf 16024775 16066986)) (.spT (.lf 14768874 14768874) (.lf 16016954 16059165))) (.lf 21227677 21227677)) (.spT (.spC (.spT (.lf 14767497 14767497) (.lf 16016954 16059165)) (.spT (.lf 14766143 14766143) (.lf 16016954 16059165))) (.lf 21223719 21223719))) (.spC (.spT (.lf 26394161 26394161) (.lf 28904608 28977837)) (.spT (.lf 26389240 26389240) (.lf 28904608 28977837)))) (.spT (.spC (.spT (.spC (.spT (.lf 14764811 14764811) (.lf 16016958 16057914)) (.spT (.lf 14763501 14763501) (.lf 16016958 16057914))) (.lf 21219890 21219890)) (.spT (.spC (.spT (.lf 14762214 14762214) (.lf 16016958 16057914)) (.spT (.lf 14760950 14760950) (.lf 16016958 16050093))) (.lf 21216190 21216190))) (.spC (.spT (.lf 26384479 26384479) (.lf 28890501 28963724)) (.spT (.lf 26379880 26379880) (.lf 28890501 28963724))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14759708 14759708) (.lf 16016958 16050106)) (.spT (.lf 14758488 14758488) (.lf 16009141 16050106))) (.lf 21212620 21212620)) (.spT (.spC (.spT (.lf 14757291 14757291) (.lf 16009141 16050106)) (.spT (.lf 14756116 14756116) (.lf 16009141 16042289))) (.lf 21209178 21209178))) (.spC (.spT (.lf 26375440 26375440) (.lf 28890501 28949617)) (.spT (.lf 26371161 26371161) (.lf 28876402 28949617)))) (.spT (.spC (.spT (.spC (.spT (.lf 14754963 14754963) (.lf 16009141 16039777)) (.spT (.lf 14753833 14753833) (.lf 16009141 16039777))) (.lf 21205865 21205865)) (.spT (.spC (.spT (.lf 14752725 14752725) (.lf 16009137 16039777)) (.spT (.lf 14751640 14751640) (.lf 16009137 16039777))) (.lf 21202681 21202681))) (.spC (.spT (.lf 26367041 26367041) (.lf 28876402 28938030)) (.spT (.lf 26363082 26363082) (.lf 28876402 28938030)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14750577 14750577) (.lf 16009137 16039775)) (.spT (.lf 14749536 14749536) (.lf 16009137 16039775))) (.lf 21199625 21199625)) (.spT (.spC (.spT (.lf 14748517 14748517) (.lf 16001324 16031962)) (.spT (.lf 14747521 14747521) (.lf 16001324 16031962))) (.lf 21196697 21196697))) (.spC (.spT (.lf 26359282 26359282) (.lf 28876395 28938010)) (.spT (.lf 26355642 26355642) (.lf 28876395 28923917)))) (.spT (.spC (.spT (.spC (.spT (.lf 14746547 14746547) (.lf 16001324 16030704)) (.spT (.lf 14745595 14745595) (.lf 16001324 16030704))) (.lf 21193898 21193898)) (.spT (.spC (.spT (.lf 14744666 14744666) (.lf 16001324 16030704)) (.spT (.lf 14743759 14743759) (.lf 16001324 16030704))) (.lf 21191226 21191226))) (.spC (.spT (.lf 26352161 26352161) (.lf 28862302 28923917)) (.spT (.lf 26348839 26348839) (.lf 28862302 28909824))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14742874 14742874) (.lf 16001324 16028193)) (.spT (.lf 14742012 14742012) (.lf 16001324 16028193))) (.lf 21188683 21188683)) (.spT (.spC (.spT (.lf 14741171 14741171) (.lf 16001320 16028190)) (.spT (.lf 14740353 14740353) (.lf 16001320 16020380))) (.lf 21186267 21186267))) (.spC (.spT (.lf 26345677 26345677) (.lf 28862302 28912335)) (.spT (.lf 26342673 26342673) (.lf 28862302 28912335)))) (.spT (.spC (.spT (.spC (.spT (.lf 14739557 14739557) (.lf 16001320 16020380)) (.spT (.lf 14738783 14738783) (.lf 16001320 16020380))) (.lf 21183979 21183979)) (.spT (.spC (.spT (.lf 14738032 14738032) (.lf 16001320 16020380)) (.spT (.lf 14737302 14737302) (.lf 16001320 16020380))) (.lf 21181819 21181819))) (.spC (.spT (.lf 26339828 26339828) (.lf 28862302 28898242)) (.spT (.lf 26337142 26337142) (.lf 28862302 28898242)))))) = true) :=
  ⟨c4_B0d_sub_192, c4_B0d_sub_193, c4_B0d_sub_194, c4_B0d_sub_195⟩
