-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P12_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:44.469924+00:00
-- url     : https://prove2.me/submissions/2fadb212-e10e-4dbb-b98c-0c28b5f44c1c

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

private theorem c4_B0b_sub_205_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14984543 14984543) (.lf 16262178 16317308)) (.spT (.lf 14980095 14980095) (.lf 16262178 16317308))) (.lf 21533446 21533446)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14975672 14975672) (.lf 16254237 16310649)) (.spT (.lf 14971276 14971276) (.lf 16246305 16302716))) (.lf 21520733 21520733)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26774350 26774350) (.lf 29318500 29440107)) (.spT (.lf 26758544 26758544) (.lf 29318500 29425792))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14966906 14966906) (.lf 16246312 16301195)) (.spT (.lf 14962563 14962563) (.lf 16238383 16293266))) (.lf 21508172 21508172)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14958245 14958245) (.lf 16238380 16293266)) (.spT (.lf 14953954 14953954) (.lf 16230455 16285341))) (.lf 21495762 21495762)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26742925 26742925) (.lf 29289897 29403831)) (.spT (.lf 26727494 26727494) (.lf 29275595 29389530))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14949688 14949688) (.lf 16222537 16277457)) (.spT (.lf 14945449 14945449) (.lf 16222537 16277457))) (.lf 21483501 21483501)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14941236 14941236) (.lf 16214608 16268271)) (.spT (.lf 14937048 14937048) (.lf 16214608 16268271))) (.lf 21471389 21471389)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26712249 26712249) (.lf 29261314 29375229)) (.spT (.lf 26697189 26697189) (.lf 29261314 29360941))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14932886 14932886) (.lf 16206695 16259101)) (.spT (.lf 14928750 14928750) (.lf 16206695 16259101))) (.lf 21459426 21459426)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14924640 14924640) (.lf 16198782 16253744)) (.spT (.lf 14920556 14920556) (.lf 16190876 16245838))) (.lf 21447611 21447611)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_205_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26682315 26682315) (.lf 29232739 29332338)) (.spT (.lf 26667625 26667625) (.lf 29218472 29318072))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_205 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14984543 14984543) (.lf 16262178 16317308)) (.spT (.lf 14980095 14980095) (.lf 16262178 16317308))) (.lf 21533446 21533446)) (.spT (.spC (.spT (.lf 14975672 14975672) (.lf 16254237 16310649)) (.spT (.lf 14971276 14971276) (.lf 16246305 16302716))) (.lf 21520733 21520733))) (.spC (.spT (.lf 26774350 26774350) (.lf 29318500 29440107)) (.spT (.lf 26758544 26758544) (.lf 29318500 29425792)))) (.spT (.spC (.spT (.spC (.spT (.lf 14966906 14966906) (.lf 16246312 16301195)) (.spT (.lf 14962563 14962563) (.lf 16238383 16293266))) (.lf 21508172 21508172)) (.spT (.spC (.spT (.lf 14958245 14958245) (.lf 16238380 16293266)) (.spT (.lf 14953954 14953954) (.lf 16230455 16285341))) (.lf 21495762 21495762))) (.spC (.spT (.lf 26742925 26742925) (.lf 29289897 29403831)) (.spT (.lf 26727494 26727494) (.lf 29275595 29389530))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14949688 14949688) (.lf 16222537 16277457)) (.spT (.lf 14945449 14945449) (.lf 16222537 16277457))) (.lf 21483501 21483501)) (.spT (.spC (.spT (.lf 14941236 14941236) (.lf 16214608 16268271)) (.spT (.lf 14937048 14937048) (.lf 16214608 16268271))) (.lf 21471389 21471389))) (.spC (.spT (.lf 26712249 26712249) (.lf 29261314 29375229)) (.spT (.lf 26697189 26697189) (.lf 29261314 29360941)))) (.spT (.spC (.spT (.spC (.spT (.lf 14932886 14932886) (.lf 16206695 16259101)) (.spT (.lf 14928750 14928750) (.lf 16206695 16259101))) (.lf 21459426 21459426)) (.spT (.spC (.spT (.lf 14924640 14924640) (.lf 16198782 16253744)) (.spT (.lf 14920556 14920556) (.lf 16190876 16245838))) (.lf 21447611 21447611))) (.spC (.spT (.lf 26682315 26682315) (.lf 29232739 29332338)) (.spT (.lf 26667625 26667625) (.lf 29218472 29318072)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩) (by decide +kernel) c4_B0b_sub_205_p0 c4_B0b_sub_205_p1) c4_B0b_sub_205_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩) (by decide +kernel) c4_B0b_sub_205_p3 c4_B0b_sub_205_p4) c4_B0b_sub_205_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩) (by decide +kernel) c4_B0b_sub_205_p6 c4_B0b_sub_205_p7) c4_B0b_sub_205_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩) (by decide +kernel) c4_B0b_sub_205_p9 c4_B0b_sub_205_p10) c4_B0b_sub_205_p11)))

private theorem c4_B0b_sub_206_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14916497 14916497) (.lf 16190876 16245883)) (.spT (.lf 14912464 14912464) (.lf 16182974 16237981))) (.lf 21435944 21435944)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14908456 14908456) (.lf 16182974 16236708)) (.spT (.lf 14904474 14904474) (.lf 16175072 16228807))) (.lf 21424425 21424425)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26653118 26653118) (.lf 29204205 29303810)) (.spT (.lf 26638795 26638795) (.lf 29189952 29289557))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14900518 14900518) (.lf 16175072 16222210)) (.spT (.lf 14896586 14896586) (.lf 16167178 16222210))) (.lf 21413051 21413051)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14892681 14892681) (.lf 16167178 16220939)) (.spT (.lf 14888800 14888800) (.lf 16159284 16213045))) (.lf 21401824 21401824)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26624653 26624653) (.lf 29175699 29271195)) (.spT (.lf 26610693 26610693) (.lf 29161460 29256956))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14884945 14884945) (.lf 16159284 16205474)) (.spT (.lf 14881115 14881115) (.lf 16151397 16205474))) (.lf 21390742 21390742)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14877310 14877310) (.lf 16151394 16202935)) (.spT (.lf 14873531 14873531) (.lf 16143511 16195053))) (.lf 21379806 21379806)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26596915 26596915) (.lf 29147221 29242703)) (.spT (.lf 26583316 26583316) (.lf 29132996 29228478))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14869777 14869777) (.lf 16143511 16195077)) (.spT (.lf 14866047 14866047) (.lf 16135632 16187198))) (.lf 21369014 21369014)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14862343 14862343) (.lf 16135628 16179324)) (.spT (.lf 14858664 14858664) (.lf 16127754 16179324))) (.lf 21358366 21358366)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_206_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26569897 26569897) (.lf 29118771 29214239)) (.spT (.lf 26556658 26556658) (.lf 29104560 29200027))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_206 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14916497 14916497) (.lf 16190876 16245883)) (.spT (.lf 14912464 14912464) (.lf 16182974 16237981))) (.lf 21435944 21435944)) (.spT (.spC (.spT (.lf 14908456 14908456) (.lf 16182974 16236708)) (.spT (.lf 14904474 14904474) (.lf 16175072 16228807))) (.lf 21424425 21424425))) (.spC (.spT (.lf 26653118 26653118) (.lf 29204205 29303810)) (.spT (.lf 26638795 26638795) (.lf 29189952 29289557)))) (.spT (.spC (.spT (.spC (.spT (.lf 14900518 14900518) (.lf 16175072 16222210)) (.spT (.lf 14896586 14896586) (.lf 16167178 16222210))) (.lf 21413051 21413051)) (.spT (.spC (.spT (.lf 14892681 14892681) (.lf 16167178 16220939)) (.spT (.lf 14888800 14888800) (.lf 16159284 16213045))) (.lf 21401824 21401824))) (.spC (.spT (.lf 26624653 26624653) (.lf 29175699 29271195)) (.spT (.lf 26610693 26610693) (.lf 29161460 29256956))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14884945 14884945) (.lf 16159284 16205474)) (.spT (.lf 14881115 14881115) (.lf 16151397 16205474))) (.lf 21390742 21390742)) (.spT (.spC (.spT (.lf 14877310 14877310) (.lf 16151394 16202935)) (.spT (.lf 14873531 14873531) (.lf 16143511 16195053))) (.lf 21379806 21379806))) (.spC (.spT (.lf 26596915 26596915) (.lf 29147221 29242703)) (.spT (.lf 26583316 26583316) (.lf 29132996 29228478)))) (.spT (.spC (.spT (.spC (.spT (.lf 14869777 14869777) (.lf 16143511 16195077)) (.spT (.lf 14866047 14866047) (.lf 16135632 16187198))) (.lf 21369014 21369014)) (.spT (.spC (.spT (.lf 14862343 14862343) (.lf 16135628 16179324)) (.spT (.lf 14858664 14858664) (.lf 16127754 16179324))) (.lf 21358366 21358366))) (.spC (.spT (.lf 26569897 26569897) (.lf 29118771 29214239)) (.spT (.lf 26556658 26556658) (.lf 29104560 29200027)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩) (by decide +kernel) c4_B0b_sub_206_p0 c4_B0b_sub_206_p1) c4_B0b_sub_206_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩) (by decide +kernel) c4_B0b_sub_206_p3 c4_B0b_sub_206_p4) c4_B0b_sub_206_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩) (by decide +kernel) c4_B0b_sub_206_p6 c4_B0b_sub_206_p7) c4_B0b_sub_206_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩) (by decide +kernel) c4_B0b_sub_206_p9 c4_B0b_sub_206_p10) c4_B0b_sub_206_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14984543 14984543) (.lf 16262178 16317308)) (.spT (.lf 14980095 14980095) (.lf 16262178 16317308))) (.lf 21533446 21533446)) (.spT (.spC (.spT (.lf 14975672 14975672) (.lf 16254237 16310649)) (.spT (.lf 14971276 14971276) (.lf 16246305 16302716))) (.lf 21520733 21520733))) (.spC (.spT (.lf 26774350 26774350) (.lf 29318500 29440107)) (.spT (.lf 26758544 26758544) (.lf 29318500 29425792)))) (.spT (.spC (.spT (.spC (.spT (.lf 14966906 14966906) (.lf 16246312 16301195)) (.spT (.lf 14962563 14962563) (.lf 16238383 16293266))) (.lf 21508172 21508172)) (.spT (.spC (.spT (.lf 14958245 14958245) (.lf 16238380 16293266)) (.spT (.lf 14953954 14953954) (.lf 16230455 16285341))) (.lf 21495762 21495762))) (.spC (.spT (.lf 26742925 26742925) (.lf 29289897 29403831)) (.spT (.lf 26727494 26727494) (.lf 29275595 29389530))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14949688 14949688) (.lf 16222537 16277457)) (.spT (.lf 14945449 14945449) (.lf 16222537 16277457))) (.lf 21483501 21483501)) (.spT (.spC (.spT (.lf 14941236 14941236) (.lf 16214608 16268271)) (.spT (.lf 14937048 14937048) (.lf 16214608 16268271))) (.lf 21471389 21471389))) (.spC (.spT (.lf 26712249 26712249) (.lf 29261314 29375229)) (.spT (.lf 26697189 26697189) (.lf 29261314 29360941)))) (.spT (.spC (.spT (.spC (.spT (.lf 14932886 14932886) (.lf 16206695 16259101)) (.spT (.lf 14928750 14928750) (.lf 16206695 16259101))) (.lf 21459426 21459426)) (.spT (.spC (.spT (.lf 14924640 14924640) (.lf 16198782 16253744)) (.spT (.lf 14920556 14920556) (.lf 16190876 16245838))) (.lf 21447611 21447611))) (.spC (.spT (.lf 26682315 26682315) (.lf 29232739 29332338)) (.spT (.lf 26667625 26667625) (.lf 29218472 29318072)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14916497 14916497) (.lf 16190876 16245883)) (.spT (.lf 14912464 14912464) (.lf 16182974 16237981))) (.lf 21435944 21435944)) (.spT (.spC (.spT (.lf 14908456 14908456) (.lf 16182974 16236708)) (.spT (.lf 14904474 14904474) (.lf 16175072 16228807))) (.lf 21424425 21424425))) (.spC (.spT (.lf 26653118 26653118) (.lf 29204205 29303810)) (.spT (.lf 26638795 26638795) (.lf 29189952 29289557)))) (.spT (.spC (.spT (.spC (.spT (.lf 14900518 14900518) (.lf 16175072 16222210)) (.spT (.lf 14896586 14896586) (.lf 16167178 16222210))) (.lf 21413051 21413051)) (.spT (.spC (.spT (.lf 14892681 14892681) (.lf 16167178 16220939)) (.spT (.lf 14888800 14888800) (.lf 16159284 16213045))) (.lf 21401824 21401824))) (.spC (.spT (.lf 26624653 26624653) (.lf 29175699 29271195)) (.spT (.lf 26610693 26610693) (.lf 29161460 29256956))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14884945 14884945) (.lf 16159284 16205474)) (.spT (.lf 14881115 14881115) (.lf 16151397 16205474))) (.lf 21390742 21390742)) (.spT (.spC (.spT (.lf 14877310 14877310) (.lf 16151394 16202935)) (.spT (.lf 14873531 14873531) (.lf 16143511 16195053))) (.lf 21379806 21379806))) (.spC (.spT (.lf 26596915 26596915) (.lf 29147221 29242703)) (.spT (.lf 26583316 26583316) (.lf 29132996 29228478)))) (.spT (.spC (.spT (.spC (.spT (.lf 14869777 14869777) (.lf 16143511 16195077)) (.spT (.lf 14866047 14866047) (.lf 16135632 16187198))) (.lf 21369014 21369014)) (.spT (.spC (.spT (.lf 14862343 14862343) (.lf 16135628 16179324)) (.spT (.lf 14858664 14858664) (.lf 16127754 16179324))) (.lf 21358366 21358366))) (.spC (.spT (.lf 26569897 26569897) (.lf 29118771 29214239)) (.spT (.lf 26556658 26556658) (.lf 29104560 29200027)))))) = true) :=
  ⟨c4_B0b_sub_205, c4_B0b_sub_206⟩
