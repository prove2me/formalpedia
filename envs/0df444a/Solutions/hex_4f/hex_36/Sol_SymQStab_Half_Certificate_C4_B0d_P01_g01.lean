-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:53.548717+00:00
-- url     : https://prove2.me/submissions/b00eb7af-c1e8-4e20-a421-9b48ac4c10e9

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

private theorem c4_B0d_sub_25_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8861420 8861420) (.lf 9716818 10236393)) (.spT (.lf 8847875 8847875) (.lf 9707343 10222180))) (.lf 14443291 14443291)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8834385 8834385) (.lf 9697903 10212345)) (.spT (.lf 8820948 8820948) (.lf 9678980 10193423))) (.lf 14418928 14418928)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18914212 18914212) (.lf 20574525 21727378)) (.spT (.lf 18891942 18891942) (.lf 20554423 21697225))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8807564 8807564) (.lf 9669530 10181681)) (.spT (.lf 8794234 8794234) (.lf 9655373 10167524))) (.lf 14394774 14394774)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8780956 8780956) (.lf 9641261 10152596)) (.spT (.lf 8767731 8767731) (.lf 9631841 10143176))) (.lf 14370828 14370828)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18869879 18869879) (.lf 20531162 21670786)) (.spT (.lf 18848021 18848021) (.lf 20511170 21650795))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8754557 8754557) (.lf 9617643 10125252)) (.spT (.lf 8741436 8741436) (.lf 9608242 10111149))) (.lf 14347087 14347087)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8728366 8728366) (.lf 9594311 10102220)) (.spT (.lf 8715347 8715347) (.lf 9584932 10088152))) (.lf 14323549 14323549)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p8 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18826365 18826365) (.lf 20487157 21632861)) (.spT (.lf 18804908 18804908) (.lf 20477129 21612805))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p9 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8702379 8702379) (.lf 9566655 10071720)) (.spT (.lf 8689462 8689462) (.lf 9557312 10057706))) (.lf 14300211 14300211)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p10 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8676595 8676595) (.lf 9543398 10049110)) (.spT (.lf 8663778 8663778) (.lf 9529412 10035123))) (.lf 14277071 14277071)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_25_p11 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18783649 18783649) (.lf 20457219 21594422)) (.spT (.lf 18762584 18762584) (.lf 20427209 21574415))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_25 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8861420 8861420) (.lf 9716818 10236393)) (.spT (.lf 8847875 8847875) (.lf 9707343 10222180))) (.lf 14443291 14443291)) (.spT (.spC (.spT (.lf 8834385 8834385) (.lf 9697903 10212345)) (.spT (.lf 8820948 8820948) (.lf 9678980 10193423))) (.lf 14418928 14418928))) (.spC (.spT (.lf 18914212 18914212) (.lf 20574525 21727378)) (.spT (.lf 18891942 18891942) (.lf 20554423 21697225)))) (.spT (.spC (.spT (.spC (.spT (.lf 8807564 8807564) (.lf 9669530 10181681)) (.spT (.lf 8794234 8794234) (.lf 9655373 10167524))) (.lf 14394774 14394774)) (.spT (.spC (.spT (.lf 8780956 8780956) (.lf 9641261 10152596)) (.spT (.lf 8767731 8767731) (.lf 9631841 10143176))) (.lf 14370828 14370828))) (.spC (.spT (.lf 18869879 18869879) (.lf 20531162 21670786)) (.spT (.lf 18848021 18848021) (.lf 20511170 21650795))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8754557 8754557) (.lf 9617643 10125252)) (.spT (.lf 8741436 8741436) (.lf 9608242 10111149))) (.lf 14347087 14347087)) (.spT (.spC (.spT (.lf 8728366 8728366) (.lf 9594311 10102220)) (.spT (.lf 8715347 8715347) (.lf 9584932 10088152))) (.lf 14323549 14323549))) (.spC (.spT (.lf 18826365 18826365) (.lf 20487157 21632861)) (.spT (.lf 18804908 18804908) (.lf 20477129 21612805)))) (.spT (.spC (.spT (.spC (.spT (.lf 8702379 8702379) (.lf 9566655 10071720)) (.spT (.lf 8689462 8689462) (.lf 9557312 10057706))) (.lf 14300211 14300211)) (.spT (.spC (.spT (.lf 8676595 8676595) (.lf 9543398 10049110)) (.spT (.lf 8663778 8663778) (.lf 9529412 10035123))) (.lf 14277071 14277071))) (.spC (.spT (.lf 18783649 18783649) (.lf 20457219 21594422)) (.spT (.lf 18762584 18762584) (.lf 20427209 21574415)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B0d_sub_25_p0 c4_B0d_sub_25_p1) c4_B0d_sub_25_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B0d_sub_25_p3 c4_B0d_sub_25_p4) c4_B0d_sub_25_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B0d_sub_25_p6 c4_B0d_sub_25_p7) c4_B0d_sub_25_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B0d_sub_25_p9 c4_B0d_sub_25_p10) c4_B0d_sub_25_p11)))

private theorem c4_B0d_sub_26_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37841241 40414183) (.spT (.lf 34846300 34846300) (.lf 37785809 40340274))) (.spC (.spT (.lf 34677169 34677169) (.lf 37620090 40156149)) (.spT (.lf 34513794 34513794) (.lf 37473423 39991149)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34355912 34355912) (.lf 37327318 39826639)) (.spT (.lf 34203276 34203276) (.lf 37181792 39662922))) (.spC (.spT (.lf 34055651 34055651) (.lf 37037010 39518104)) (.spT (.lf 33912819 33912819) (.lf 36928609 39373570)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33774571 33774571) (.lf 36803061 39230460)) (.spT (.lf 33640712 33640712) (.lf 36695450 39104913))) (.spC (.spT (.lf 33511058 33511058) (.lf 36552309 38961816)) (.spT (.lf 33385434 33385434) (.lf 36445379 38837064)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33263675 33263675) (.lf 36339007 38712844)) (.spT (.lf 33145624 33145624) (.lf 36232753 38606590))) (.spC (.spT (.lf 33031133 33031133) (.lf 36126843 38482988)) (.spT (.lf 32920063 32920063) (.lf 36021106 38359628)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32812280 32812280) (.lf 35921512 38243525)) (.spT (.lf 32707657 32707657) (.lf 35833899 38155912))) (.spC (.spT (.lf 32606075 32606075) (.lf 35746379 38050904)) (.spT (.lf 32507420 32507420) (.lf 35659235 37963760)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32411582 32411582) (.lf 35571775 37858810)) (.spT (.lf 32318459 32318459) (.lf 35485014 37754698))) (.spC (.spT (.lf 32227952 32227952) (.lf 35398592 37668242)) (.spT (.lf 32139968 32139968) (.lf 35329521 37581904)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32054417 32054417) (.lf 35245114 37479855)) (.spT (.lf 31971214 31971214) (.lf 35176310 37411050))) (.spC (.spT (.lf 31890278 31890278) (.lf 35090472 37325212)) (.spT (.lf 31811530 31811530) (.lf 35039120 37239626)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_26_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31734898 31734898) (.lf 34971033 37171380)) (.spT (.lf 31660309 31660309) (.lf 34902797 37103144))) (.spC (.spT (.lf 31587696 31587696) (.lf 34834693 37018015)) (.spT (.lf 31516994 31516994) (.lf 34766723 36950044)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_26 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37841241 40414183) (.spT (.lf 34846300 34846300) (.lf 37785809 40340274))) (.spC (.spT (.lf 34677169 34677169) (.lf 37620090 40156149)) (.spT (.lf 34513794 34513794) (.lf 37473423 39991149)))) (.spC (.spC (.spT (.lf 34355912 34355912) (.lf 37327318 39826639)) (.spT (.lf 34203276 34203276) (.lf 37181792 39662922))) (.spC (.spT (.lf 34055651 34055651) (.lf 37037010 39518104)) (.spT (.lf 33912819 33912819) (.lf 36928609 39373570))))) (.spC (.spC (.spC (.spT (.lf 33774571 33774571) (.lf 36803061 39230460)) (.spT (.lf 33640712 33640712) (.lf 36695450 39104913))) (.spC (.spT (.lf 33511058 33511058) (.lf 36552309 38961816)) (.spT (.lf 33385434 33385434) (.lf 36445379 38837064)))) (.spC (.spC (.spT (.lf 33263675 33263675) (.lf 36339007 38712844)) (.spT (.lf 33145624 33145624) (.lf 36232753 38606590))) (.spC (.spT (.lf 33031133 33031133) (.lf 36126843 38482988)) (.spT (.lf 32920063 32920063) (.lf 36021106 38359628)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32812280 32812280) (.lf 35921512 38243525)) (.spT (.lf 32707657 32707657) (.lf 35833899 38155912))) (.spC (.spT (.lf 32606075 32606075) (.lf 35746379 38050904)) (.spT (.lf 32507420 32507420) (.lf 35659235 37963760)))) (.spC (.spC (.spT (.lf 32411582 32411582) (.lf 35571775 37858810)) (.spT (.lf 32318459 32318459) (.lf 35485014 37754698))) (.spC (.spT (.lf 32227952 32227952) (.lf 35398592 37668242)) (.spT (.lf 32139968 32139968) (.lf 35329521 37581904))))) (.spC (.spC (.spC (.spT (.lf 32054417 32054417) (.lf 35245114 37479855)) (.spT (.lf 31971214 31971214) (.lf 35176310 37411050))) (.spC (.spT (.lf 31890278 31890278) (.lf 35090472 37325212)) (.spT (.lf 31811530 31811530) (.lf 35039120 37239626)))) (.spC (.spC (.spT (.lf 31734898 31734898) (.lf 34971033 37171380)) (.spT (.lf 31660309 31660309) (.lf 34902797 37103144))) (.spC (.spT (.lf 31587696 31587696) (.lf 34834693 37018015)) (.spT (.lf 31516994 31516994) (.lf 34766723 36950044))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B0d_sub_26_p0 c4_B0d_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B0d_sub_26_p2 c4_B0d_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B0d_sub_26_p4 c4_B0d_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B0d_sub_26_p6 c4_B0d_sub_26_p7)))

private theorem c4_B0d_sub_27_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31448141 31448141) (.lf 34715123 36883743)) (.spT (.lf 31381078 31381078) (.lf 34647386 36816006))) (.spC (.spT (.lf 31315746 31315746) (.lf 34596642 36748352)) (.spT (.lf 31252093 31252093) (.lf 34546012 36697722)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31190065 31190065) (.lf 34495547 36630413)) (.spT (.lf 31129611 31129611) (.lf 34428239 36563105))) (.spC (.spT (.lf 31070685 31070685) (.lf 34394683 36512771)) (.spT (.lf 31013239 31013239) (.lf 34327571 36445660)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30957228 30957228) (.lf 34293882 36395388)) (.spT (.lf 30902611 30902611) (.lf 34243695 36345202))) (.spC (.spT (.lf 30849346 30849346) (.lf 34193550 36295032)) (.spT (.lf 30797393 30797393) (.lf 34160174 36244968)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30746714 30746714) (.lf 34110273 36195099)) (.spT (.lf 30697273 30697273) (.lf 34060331 36145158))) (.spC (.spT (.lf 30649034 30649034) (.lf 34027077 36095256)) (.spT (.lf 30601964 30601964) (.lf 33993864 36045436)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30556029 30556029) (.lf 33945578 35997332)) (.spT (.lf 30511199 30511199) (.lf 33912444 35964198))) (.spC (.spT (.lf 30467443 30467443) (.lf 33879343 35914562)) (.spT (.lf 30424731 30424731) (.lf 33846274 35881493)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30383035 30383035) (.lf 33796734 35831922)) (.spT (.lf 30342329 30342329) (.lf 33763730 35798917))) (.spC (.spT (.lf 30302585 30302585) (.lf 33730789 35749458)) (.spT (.lf 30263778 30263778) (.lf 33697849 35716518)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30225884 30225884) (.lf 33681667 35684026)) (.spT (.lf 30188878 30188878) (.lf 33648791 35651150))) (.spC (.spT (.lf 30152739 30152739) (.lf 33615947 35618306)) (.spT (.lf 30117443 30117443) (.lf 33583134 35585494)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_27_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30082970 30082970) (.lf 33566800 35552754)) (.spT (.lf 30049299 30049299) (.lf 33534036 35519990))) (.spC (.spT (.lf 30016409 30016409) (.lf 33501296 35487234)) (.spT (.lf 29984281 29984281) (.lf 33484938 35454517)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_27 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31448141 31448141) (.lf 34715123 36883743)) (.spT (.lf 31381078 31381078) (.lf 34647386 36816006))) (.spC (.spT (.lf 31315746 31315746) (.lf 34596642 36748352)) (.spT (.lf 31252093 31252093) (.lf 34546012 36697722)))) (.spC (.spC (.spT (.lf 31190065 31190065) (.lf 34495547 36630413)) (.spT (.lf 31129611 31129611) (.lf 34428239 36563105))) (.spC (.spT (.lf 31070685 31070685) (.lf 34394683 36512771)) (.spT (.lf 31013239 31013239) (.lf 34327571 36445660))))) (.spC (.spC (.spC (.spT (.lf 30957228 30957228) (.lf 34293882 36395388)) (.spT (.lf 30902611 30902611) (.lf 34243695 36345202))) (.spC (.spT (.lf 30849346 30849346) (.lf 34193550 36295032)) (.spT (.lf 30797393 30797393) (.lf 34160174 36244968)))) (.spC (.spC (.spT (.lf 30746714 30746714) (.lf 34110273 36195099)) (.spT (.lf 30697273 30697273) (.lf 34060331 36145158))) (.spC (.spT (.lf 30649034 30649034) (.lf 34027077 36095256)) (.spT (.lf 30601964 30601964) (.lf 33993864 36045436)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30556029 30556029) (.lf 33945578 35997332)) (.spT (.lf 30511199 30511199) (.lf 33912444 35964198))) (.spC (.spT (.lf 30467443 30467443) (.lf 33879343 35914562)) (.spT (.lf 30424731 30424731) (.lf 33846274 35881493)))) (.spC (.spC (.spT (.lf 30383035 30383035) (.lf 33796734 35831922)) (.spT (.lf 30342329 30342329) (.lf 33763730 35798917))) (.spC (.spT (.lf 30302585 30302585) (.lf 33730789 35749458)) (.spT (.lf 30263778 30263778) (.lf 33697849 35716518))))) (.spC (.spC (.spC (.spT (.lf 30225884 30225884) (.lf 33681667 35684026)) (.spT (.lf 30188878 30188878) (.lf 33648791 35651150))) (.spC (.spT (.lf 30152739 30152739) (.lf 33615947 35618306)) (.spT (.lf 30117443 30117443) (.lf 33583134 35585494)))) (.spC (.spC (.spT (.lf 30082970 30082970) (.lf 33566800 35552754)) (.spT (.lf 30049299 30049299) (.lf 33534036 35519990))) (.spC (.spT (.lf 30016409 30016409) (.lf 33501296 35487234)) (.spT (.lf 29984281 29984281) (.lf 33484938 35454517))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B0d_sub_27_p0 c4_B0d_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B0d_sub_27_p2 c4_B0d_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0d_sub_27_p4 c4_B0d_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0d_sub_27_p6 c4_B0d_sub_27_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8861420 8861420) (.lf 9716818 10236393)) (.spT (.lf 8847875 8847875) (.lf 9707343 10222180))) (.lf 14443291 14443291)) (.spT (.spC (.spT (.lf 8834385 8834385) (.lf 9697903 10212345)) (.spT (.lf 8820948 8820948) (.lf 9678980 10193423))) (.lf 14418928 14418928))) (.spC (.spT (.lf 18914212 18914212) (.lf 20574525 21727378)) (.spT (.lf 18891942 18891942) (.lf 20554423 21697225)))) (.spT (.spC (.spT (.spC (.spT (.lf 8807564 8807564) (.lf 9669530 10181681)) (.spT (.lf 8794234 8794234) (.lf 9655373 10167524))) (.lf 14394774 14394774)) (.spT (.spC (.spT (.lf 8780956 8780956) (.lf 9641261 10152596)) (.spT (.lf 8767731 8767731) (.lf 9631841 10143176))) (.lf 14370828 14370828))) (.spC (.spT (.lf 18869879 18869879) (.lf 20531162 21670786)) (.spT (.lf 18848021 18848021) (.lf 20511170 21650795))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8754557 8754557) (.lf 9617643 10125252)) (.spT (.lf 8741436 8741436) (.lf 9608242 10111149))) (.lf 14347087 14347087)) (.spT (.spC (.spT (.lf 8728366 8728366) (.lf 9594311 10102220)) (.spT (.lf 8715347 8715347) (.lf 9584932 10088152))) (.lf 14323549 14323549))) (.spC (.spT (.lf 18826365 18826365) (.lf 20487157 21632861)) (.spT (.lf 18804908 18804908) (.lf 20477129 21612805)))) (.spT (.spC (.spT (.spC (.spT (.lf 8702379 8702379) (.lf 9566655 10071720)) (.spT (.lf 8689462 8689462) (.lf 9557312 10057706))) (.lf 14300211 14300211)) (.spT (.spC (.spT (.lf 8676595 8676595) (.lf 9543398 10049110)) (.spT (.lf 8663778 8663778) (.lf 9529412 10035123))) (.lf 14277071 14277071))) (.spC (.spT (.lf 18783649 18783649) (.lf 20457219 21594422)) (.spT (.lf 18762584 18762584) (.lf 20427209 21574415)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37841241 40414183) (.spT (.lf 34846300 34846300) (.lf 37785809 40340274))) (.spC (.spT (.lf 34677169 34677169) (.lf 37620090 40156149)) (.spT (.lf 34513794 34513794) (.lf 37473423 39991149)))) (.spC (.spC (.spT (.lf 34355912 34355912) (.lf 37327318 39826639)) (.spT (.lf 34203276 34203276) (.lf 37181792 39662922))) (.spC (.spT (.lf 34055651 34055651) (.lf 37037010 39518104)) (.spT (.lf 33912819 33912819) (.lf 36928609 39373570))))) (.spC (.spC (.spC (.spT (.lf 33774571 33774571) (.lf 36803061 39230460)) (.spT (.lf 33640712 33640712) (.lf 36695450 39104913))) (.spC (.spT (.lf 33511058 33511058) (.lf 36552309 38961816)) (.spT (.lf 33385434 33385434) (.lf 36445379 38837064)))) (.spC (.spC (.spT (.lf 33263675 33263675) (.lf 36339007 38712844)) (.spT (.lf 33145624 33145624) (.lf 36232753 38606590))) (.spC (.spT (.lf 33031133 33031133) (.lf 36126843 38482988)) (.spT (.lf 32920063 32920063) (.lf 36021106 38359628)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32812280 32812280) (.lf 35921512 38243525)) (.spT (.lf 32707657 32707657) (.lf 35833899 38155912))) (.spC (.spT (.lf 32606075 32606075) (.lf 35746379 38050904)) (.spT (.lf 32507420 32507420) (.lf 35659235 37963760)))) (.spC (.spC (.spT (.lf 32411582 32411582) (.lf 35571775 37858810)) (.spT (.lf 32318459 32318459) (.lf 35485014 37754698))) (.spC (.spT (.lf 32227952 32227952) (.lf 35398592 37668242)) (.spT (.lf 32139968 32139968) (.lf 35329521 37581904))))) (.spC (.spC (.spC (.spT (.lf 32054417 32054417) (.lf 35245114 37479855)) (.spT (.lf 31971214 31971214) (.lf 35176310 37411050))) (.spC (.spT (.lf 31890278 31890278) (.lf 35090472 37325212)) (.spT (.lf 31811530 31811530) (.lf 35039120 37239626)))) (.spC (.spC (.spT (.lf 31734898 31734898) (.lf 34971033 37171380)) (.spT (.lf 31660309 31660309) (.lf 34902797 37103144))) (.spC (.spT (.lf 31587696 31587696) (.lf 34834693 37018015)) (.spT (.lf 31516994 31516994) (.lf 34766723 36950044))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31448141 31448141) (.lf 34715123 36883743)) (.spT (.lf 31381078 31381078) (.lf 34647386 36816006))) (.spC (.spT (.lf 31315746 31315746) (.lf 34596642 36748352)) (.spT (.lf 31252093 31252093) (.lf 34546012 36697722)))) (.spC (.spC (.spT (.lf 31190065 31190065) (.lf 34495547 36630413)) (.spT (.lf 31129611 31129611) (.lf 34428239 36563105))) (.spC (.spT (.lf 31070685 31070685) (.lf 34394683 36512771)) (.spT (.lf 31013239 31013239) (.lf 34327571 36445660))))) (.spC (.spC (.spC (.spT (.lf 30957228 30957228) (.lf 34293882 36395388)) (.spT (.lf 30902611 30902611) (.lf 34243695 36345202))) (.spC (.spT (.lf 30849346 30849346) (.lf 34193550 36295032)) (.spT (.lf 30797393 30797393) (.lf 34160174 36244968)))) (.spC (.spC (.spT (.lf 30746714 30746714) (.lf 34110273 36195099)) (.spT (.lf 30697273 30697273) (.lf 34060331 36145158))) (.spC (.spT (.lf 30649034 30649034) (.lf 34027077 36095256)) (.spT (.lf 30601964 30601964) (.lf 33993864 36045436)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30556029 30556029) (.lf 33945578 35997332)) (.spT (.lf 30511199 30511199) (.lf 33912444 35964198))) (.spC (.spT (.lf 30467443 30467443) (.lf 33879343 35914562)) (.spT (.lf 30424731 30424731) (.lf 33846274 35881493)))) (.spC (.spC (.spT (.lf 30383035 30383035) (.lf 33796734 35831922)) (.spT (.lf 30342329 30342329) (.lf 33763730 35798917))) (.spC (.spT (.lf 30302585 30302585) (.lf 33730789 35749458)) (.spT (.lf 30263778 30263778) (.lf 33697849 35716518))))) (.spC (.spC (.spC (.spT (.lf 30225884 30225884) (.lf 33681667 35684026)) (.spT (.lf 30188878 30188878) (.lf 33648791 35651150))) (.spC (.spT (.lf 30152739 30152739) (.lf 33615947 35618306)) (.spT (.lf 30117443 30117443) (.lf 33583134 35585494)))) (.spC (.spC (.spT (.lf 30082970 30082970) (.lf 33566800 35552754)) (.spT (.lf 30049299 30049299) (.lf 33534036 35519990))) (.spC (.spT (.lf 30016409 30016409) (.lf 33501296 35487234)) (.spT (.lf 29984281 29984281) (.lf 33484938 35454517))))))) = true) :=
  ⟨c4_B0d_sub_25, c4_B0d_sub_26, c4_B0d_sub_27⟩
