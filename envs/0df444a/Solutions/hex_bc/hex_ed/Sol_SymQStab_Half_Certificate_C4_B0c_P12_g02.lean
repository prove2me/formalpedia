-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P12_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:12:04.234792+00:00
-- url     : https://prove2.me/submissions/c5b61571-bfa7-49f6-8824-3a7350fe9f81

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

private theorem c4_B0c_sub_203_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14655179 14655179) (.lf 15920736 15935412)) (.spT (.lf 14654498 14654498) (.lf 15920736 15935412))) (.lf 21062773 21062773)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14653839 14653839) (.lf 15920733 15935409)) (.spT (.lf 14653202 14653202) (.lf 15920733 15935409))) (.lf 21060879 21060879)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26189123 26189123) (.lf 28716943 28740644)) (.spT (.lf 26186767 26186767) (.lf 28716943 28740644))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14652587 14652587) (.lf 15920733 15934166)) (.spT (.lf 14651994 14651994) (.lf 15920733 15934166))) (.lf 21059110 21059110)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14651423 14651423) (.lf 15920733 15932910)) (.spT (.lf 14650874 14650874) (.lf 15912963 15925140))) (.lf 21057469 21057469)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26184569 26184569) (.lf 28716943 28743142)) (.spT (.lf 26182528 26182528) (.lf 28716943 28743142))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14650347 14650347) (.lf 15912963 15925140)) (.spT (.lf 14649842 14649842) (.lf 15912963 15925140))) (.lf 21055954 21055954)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14649359 14649359) (.lf 15912963 15925140)) (.spT (.lf 14648898 14648898) (.lf 15912963 15925140))) (.lf 21054565 21054565)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26180644 26180644) (.lf 28716943 28729120)) (.spT (.lf 26178918 26178918) (.lf 28716943 28729120))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14648459 14648459) (.lf 15912963 15925140)) (.spT (.lf 14648041 14648041) (.lf 15912963 15925140))) (.lf 21053303 21053303)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14647646 14647646) (.lf 15912963 15925140)) (.spT (.lf 14647273 14647273) (.lf 15912963 15925140))) (.lf 21052168 21052168)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_203_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26177348 26177348) (.lf 28716936 28729113)) (.spT (.lf 26175936 26175936) (.lf 28716936 28729113))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_203 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14655179 14655179) (.lf 15920736 15935412)) (.spT (.lf 14654498 14654498) (.lf 15920736 15935412))) (.lf 21062773 21062773)) (.spT (.spC (.spT (.lf 14653839 14653839) (.lf 15920733 15935409)) (.spT (.lf 14653202 14653202) (.lf 15920733 15935409))) (.lf 21060879 21060879))) (.spC (.spT (.lf 26189123 26189123) (.lf 28716943 28740644)) (.spT (.lf 26186767 26186767) (.lf 28716943 28740644)))) (.spT (.spC (.spT (.spC (.spT (.lf 14652587 14652587) (.lf 15920733 15934166)) (.spT (.lf 14651994 14651994) (.lf 15920733 15934166))) (.lf 21059110 21059110)) (.spT (.spC (.spT (.lf 14651423 14651423) (.lf 15920733 15932910)) (.spT (.lf 14650874 14650874) (.lf 15912963 15925140))) (.lf 21057469 21057469))) (.spC (.spT (.lf 26184569 26184569) (.lf 28716943 28743142)) (.spT (.lf 26182528 26182528) (.lf 28716943 28743142))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14650347 14650347) (.lf 15912963 15925140)) (.spT (.lf 14649842 14649842) (.lf 15912963 15925140))) (.lf 21055954 21055954)) (.spT (.spC (.spT (.lf 14649359 14649359) (.lf 15912963 15925140)) (.spT (.lf 14648898 14648898) (.lf 15912963 15925140))) (.lf 21054565 21054565))) (.spC (.spT (.lf 26180644 26180644) (.lf 28716943 28729120)) (.spT (.lf 26178918 26178918) (.lf 28716943 28729120)))) (.spT (.spC (.spT (.spC (.spT (.lf 14648459 14648459) (.lf 15912963 15925140)) (.spT (.lf 14648041 14648041) (.lf 15912963 15925140))) (.lf 21053303 21053303)) (.spT (.spC (.spT (.lf 14647646 14647646) (.lf 15912963 15925140)) (.spT (.lf 14647273 14647273) (.lf 15912963 15925140))) (.lf 21052168 21052168))) (.spC (.spT (.lf 26177348 26177348) (.lf 28716936 28729113)) (.spT (.lf 26175936 26175936) (.lf 28716936 28729113)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩) (by decide +kernel) c4_B0c_sub_203_p0 c4_B0c_sub_203_p1) c4_B0c_sub_203_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩) (by decide +kernel) c4_B0c_sub_203_p3 c4_B0c_sub_203_p4) c4_B0c_sub_203_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩) (by decide +kernel) c4_B0c_sub_203_p6 c4_B0c_sub_203_p7) c4_B0c_sub_203_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩) (by decide +kernel) c4_B0c_sub_203_p9 c4_B0c_sub_203_p10) c4_B0c_sub_203_p11)))

private theorem c4_B0c_sub_204_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14646922 14646922) (.lf 15912966 15925144)) (.spT (.lf 14646593 14646593) (.lf 15912966 15917374))) (.lf 21051158 21051158)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14646286 14646286) (.lf 15912966 15923893)) (.spT (.lf 14646000 14646000) (.lf 15912966 15916123))) (.lf 21050275 21050275)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26174681 26174681) (.lf 28716943 28729120)) (.spT (.lf 26173583 26173583) (.lf 28716943 28729120))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14645737 14645737) (.lf 15912966 15916123)) (.spT (.lf 14645496 14645496) (.lf 15912966 15916123))) (.lf 21049518 21049518)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14645276 14645276) (.lf 15912966 15916123)) (.spT (.lf 14645079 14645079) (.lf 15912966 15916123))) (.lf 21048887 21048887)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26172642 26172642) (.lf 28702927 28715105)) (.spT (.lf 26171858 26171858) (.lf 28702927 28715105))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14644903 14644903) (.lf 15912966 15916123)) (.spT (.lf 14644750 14644750) (.lf 15912966 15916123))) (.lf 21048383 21048383)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14644618 14644618) (.lf 15912966 15916123)) (.spT (.lf 14644508 14644508) (.lf 15912966 15916123))) (.lf 21048005 21048005)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26171230 26171230) (.lf 28716943 28715105)) (.spT (.lf 26170760 26170760) (.lf 28716943 28715105))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14644421 14644421) (.lf 15912966 15913626)) (.spT (.lf 14644355 14644355) (.lf 15912966 15913626))) (.lf 21047752 21047752)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14644311 14644311) (.lf 15912966 15913626)) (.spT (.lf 14644289 14644289) (.lf 15912966 15913626))) (.lf 21047626 21047626)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_204_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26170446 26170446) (.lf 28716943 28717602)) (.spT (.lf 26170289 26170289) (.lf 28716943 28717602))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_204 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14646922 14646922) (.lf 15912966 15925144)) (.spT (.lf 14646593 14646593) (.lf 15912966 15917374))) (.lf 21051158 21051158)) (.spT (.spC (.spT (.lf 14646286 14646286) (.lf 15912966 15923893)) (.spT (.lf 14646000 14646000) (.lf 15912966 15916123))) (.lf 21050275 21050275))) (.spC (.spT (.lf 26174681 26174681) (.lf 28716943 28729120)) (.spT (.lf 26173583 26173583) (.lf 28716943 28729120)))) (.spT (.spC (.spT (.spC (.spT (.lf 14645737 14645737) (.lf 15912966 15916123)) (.spT (.lf 14645496 14645496) (.lf 15912966 15916123))) (.lf 21049518 21049518)) (.spT (.spC (.spT (.lf 14645276 14645276) (.lf 15912966 15916123)) (.spT (.lf 14645079 14645079) (.lf 15912966 15916123))) (.lf 21048887 21048887))) (.spC (.spT (.lf 26172642 26172642) (.lf 28702927 28715105)) (.spT (.lf 26171858 26171858) (.lf 28702927 28715105))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14644903 14644903) (.lf 15912966 15916123)) (.spT (.lf 14644750 14644750) (.lf 15912966 15916123))) (.lf 21048383 21048383)) (.spT (.spC (.spT (.lf 14644618 14644618) (.lf 15912966 15916123)) (.spT (.lf 14644508 14644508) (.lf 15912966 15916123))) (.lf 21048005 21048005))) (.spC (.spT (.lf 26171230 26171230) (.lf 28716943 28715105)) (.spT (.lf 26170760 26170760) (.lf 28716943 28715105)))) (.spT (.spC (.spT (.spC (.spT (.lf 14644421 14644421) (.lf 15912966 15913626)) (.spT (.lf 14644355 14644355) (.lf 15912966 15913626))) (.lf 21047752 21047752)) (.spT (.spC (.spT (.lf 14644311 14644311) (.lf 15912966 15913626)) (.spT (.lf 14644289 14644289) (.lf 15912966 15913626))) (.lf 21047626 21047626))) (.spC (.spT (.lf 26170446 26170446) (.lf 28716943 28717602)) (.spT (.lf 26170289 26170289) (.lf 28716943 28717602)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩) (by decide +kernel) c4_B0c_sub_204_p0 c4_B0c_sub_204_p1) c4_B0c_sub_204_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩) (by decide +kernel) c4_B0c_sub_204_p3 c4_B0c_sub_204_p4) c4_B0c_sub_204_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩) (by decide +kernel) c4_B0c_sub_204_p6 c4_B0c_sub_204_p7) c4_B0c_sub_204_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩) (by decide +kernel) c4_B0c_sub_204_p9 c4_B0c_sub_204_p10) c4_B0c_sub_204_p11)))

private theorem c4_B0c_sub_205_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40973200 40973200) (.lf 51743253 51743253)) (.spT (.lf 40907200 40907200) (.lf 51659905 51659905))) (.spC (.spT (.lf 40842490 40842490) (.lf 51578185 51578185)) (.spT (.lf 40779055 40779055) (.lf 51498076 51498076)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40716884 40716884) (.lf 51419563 51419563)) (.spT (.lf 40655963 40655963) (.lf 51342629 51342629))) (.spC (.spT (.lf 40596282 40596282) (.lf 51267261 51267261)) (.spT (.lf 40537829 40537829) (.lf 51193442 51193442)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40480591 40480591) (.lf 51121159 51121159)) (.spT (.lf 40424559 40424559) (.lf 51050398 51050398))) (.spC (.spT (.lf 40369720 40369720) (.lf 50981145 50981145)) (.spT (.lf 40316066 40316066) (.lf 50913388 50913388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40263585 40263585) (.lf 50847112 50847112)) (.spT (.lf 40212268 40212268) (.lf 50782306 50782306))) (.spC (.spT (.lf 40162104 40162104) (.lf 50718956 50718956)) (.spT (.lf 40113086 40113086) (.lf 50657053 50657053)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40065202 40065202) (.lf 50596583 50596583)) (.spT (.lf 40018445 40018445) (.lf 50537536 50537536))) (.spC (.spT (.lf 39972806 39972806) (.lf 50479900 50479900)) (.spT (.lf 39928276 39928276) (.lf 50423665 50423665)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39884848 39884848) (.lf 50368821 50368821)) (.spT (.lf 39842513 39842513) (.lf 50315358 50315358))) (.spC (.spT (.lf 39801263 39801263) (.lf 50263266 50263266)) (.spT (.lf 39761091 39761091) (.lf 50212535 50212535)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39721990 39721990) (.lf 50163156 50163156)) (.spT (.lf 39683953 39683953) (.lf 50115120 50115120))) (.spC (.spT (.lf 39646973 39646973) (.lf 50068420 50068420)) (.spT (.lf 39611043 39611043) (.lf 50023045 50023045)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_205_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39576157 39576157) (.lf 49978989 49978989)) (.spT (.lf 39542308 39542308) (.lf 49936243 49936243))) (.spC (.spT (.lf 39509492 39509492) (.lf 49894800 49894800)) (.spT (.lf 39477701 39477701) (.lf 49854653 49854653)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_205 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40973200 40973200) (.lf 51743253 51743253)) (.spT (.lf 40907200 40907200) (.lf 51659905 51659905))) (.spC (.spT (.lf 40842490 40842490) (.lf 51578185 51578185)) (.spT (.lf 40779055 40779055) (.lf 51498076 51498076)))) (.spC (.spC (.spT (.lf 40716884 40716884) (.lf 51419563 51419563)) (.spT (.lf 40655963 40655963) (.lf 51342629 51342629))) (.spC (.spT (.lf 40596282 40596282) (.lf 51267261 51267261)) (.spT (.lf 40537829 40537829) (.lf 51193442 51193442))))) (.spC (.spC (.spC (.spT (.lf 40480591 40480591) (.lf 51121159 51121159)) (.spT (.lf 40424559 40424559) (.lf 51050398 51050398))) (.spC (.spT (.lf 40369720 40369720) (.lf 50981145 50981145)) (.spT (.lf 40316066 40316066) (.lf 50913388 50913388)))) (.spC (.spC (.spT (.lf 40263585 40263585) (.lf 50847112 50847112)) (.spT (.lf 40212268 40212268) (.lf 50782306 50782306))) (.spC (.spT (.lf 40162104 40162104) (.lf 50718956 50718956)) (.spT (.lf 40113086 40113086) (.lf 50657053 50657053)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40065202 40065202) (.lf 50596583 50596583)) (.spT (.lf 40018445 40018445) (.lf 50537536 50537536))) (.spC (.spT (.lf 39972806 39972806) (.lf 50479900 50479900)) (.spT (.lf 39928276 39928276) (.lf 50423665 50423665)))) (.spC (.spC (.spT (.lf 39884848 39884848) (.lf 50368821 50368821)) (.spT (.lf 39842513 39842513) (.lf 50315358 50315358))) (.spC (.spT (.lf 39801263 39801263) (.lf 50263266 50263266)) (.spT (.lf 39761091 39761091) (.lf 50212535 50212535))))) (.spC (.spC (.spC (.spT (.lf 39721990 39721990) (.lf 50163156 50163156)) (.spT (.lf 39683953 39683953) (.lf 50115120 50115120))) (.spC (.spT (.lf 39646973 39646973) (.lf 50068420 50068420)) (.spT (.lf 39611043 39611043) (.lf 50023045 50023045)))) (.spC (.spC (.spT (.lf 39576157 39576157) (.lf 49978989 49978989)) (.spT (.lf 39542308 39542308) (.lf 49936243 49936243))) (.spC (.spT (.lf 39509492 39509492) (.lf 49894800 49894800)) (.spT (.lf 39477701 39477701) (.lf 49854653 49854653))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0c_sub_205_p0 c4_B0c_sub_205_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0c_sub_205_p2 c4_B0c_sub_205_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0c_sub_205_p4 c4_B0c_sub_205_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0c_sub_205_p6 c4_B0c_sub_205_p7)))

private theorem c4_B0c_sub_206_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39446930 39446930) (.lf 49815794 49815794)) (.spT (.lf 39417174 39417174) (.lf 49778217 49778217))) (.spC (.spT (.lf 39388428 39388428) (.lf 49741915 49741915)) (.spT (.lf 39360687 39360687) (.lf 49706881 49706881)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39333945 39333945) (.lf 49673111 49673111)) (.spT (.lf 39308199 39308199) (.lf 49640596 49640596))) (.spC (.spT (.lf 39283443 39283443) (.lf 49609333 49609333)) (.spT (.lf 39259673 39259673) (.lf 49579316 49579316)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39236886 39236886) (.lf 49550539 49550539)) (.spT (.lf 39215078 39215078) (.lf 49522998 49522998))) (.spC (.spT (.lf 39194244 39194244) (.lf 49496688 49496688)) (.spT (.lf 39174381 39174381) (.lf 49471604 49471604)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39155485 39155485) (.lf 49447742 49447742)) (.spT (.lf 39137555 39137555) (.lf 49425098 49425098))) (.spC (.spT (.lf 39120585 39120585) (.lf 49403668 49403668)) (.spT (.lf 39104574 39104574) (.lf 49383448 49383448)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39089519 39089519) (.lf 49364436 49364436)) (.spT (.lf 39075417 39075417) (.lf 49346627 49346627))) (.spC (.spT (.lf 39062266 39062266) (.lf 49330019 49330019)) (.spT (.lf 39050064 39050064) (.lf 49314609 49314609)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39038808 39038808) (.lf 49300394 49300394)) (.spT (.lf 39028496 39028496) (.lf 49287373 49287373))) (.spC (.spT (.lf 39019128 39019128) (.lf 49275542 49275542)) (.spT (.lf 39010701 39010701) (.lf 49264899 49264899)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39003214 39003214) (.lf 49255444 49255444)) (.spT (.lf 38996665 38996665) (.lf 49247174 49247174))) (.spC (.spT (.lf 38991054 38991054) (.lf 49240088 49240088)) (.spT (.lf 38986380 38986380) (.lf 49234185 49234185)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_206_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38982641 38982641) (.lf 49229464 49229464)) (.spT (.lf 38979838 38979838) (.lf 49225924 49225924))) (.spC (.spT (.lf 38977969 38977969) (.lf 49223564 49223564)) (.spT (.lf 38977035 38977035) (.lf 49222384 49222384)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_206 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39446930 39446930) (.lf 49815794 49815794)) (.spT (.lf 39417174 39417174) (.lf 49778217 49778217))) (.spC (.spT (.lf 39388428 39388428) (.lf 49741915 49741915)) (.spT (.lf 39360687 39360687) (.lf 49706881 49706881)))) (.spC (.spC (.spT (.lf 39333945 39333945) (.lf 49673111 49673111)) (.spT (.lf 39308199 39308199) (.lf 49640596 49640596))) (.spC (.spT (.lf 39283443 39283443) (.lf 49609333 49609333)) (.spT (.lf 39259673 39259673) (.lf 49579316 49579316))))) (.spC (.spC (.spC (.spT (.lf 39236886 39236886) (.lf 49550539 49550539)) (.spT (.lf 39215078 39215078) (.lf 49522998 49522998))) (.spC (.spT (.lf 39194244 39194244) (.lf 49496688 49496688)) (.spT (.lf 39174381 39174381) (.lf 49471604 49471604)))) (.spC (.spC (.spT (.lf 39155485 39155485) (.lf 49447742 49447742)) (.spT (.lf 39137555 39137555) (.lf 49425098 49425098))) (.spC (.spT (.lf 39120585 39120585) (.lf 49403668 49403668)) (.spT (.lf 39104574 39104574) (.lf 49383448 49383448)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39089519 39089519) (.lf 49364436 49364436)) (.spT (.lf 39075417 39075417) (.lf 49346627 49346627))) (.spC (.spT (.lf 39062266 39062266) (.lf 49330019 49330019)) (.spT (.lf 39050064 39050064) (.lf 49314609 49314609)))) (.spC (.spC (.spT (.lf 39038808 39038808) (.lf 49300394 49300394)) (.spT (.lf 39028496 39028496) (.lf 49287373 49287373))) (.spC (.spT (.lf 39019128 39019128) (.lf 49275542 49275542)) (.spT (.lf 39010701 39010701) (.lf 49264899 49264899))))) (.spC (.spC (.spC (.spT (.lf 39003214 39003214) (.lf 49255444 49255444)) (.spT (.lf 38996665 38996665) (.lf 49247174 49247174))) (.spC (.spT (.lf 38991054 38991054) (.lf 49240088 49240088)) (.spT (.lf 38986380 38986380) (.lf 49234185 49234185)))) (.spC (.spC (.spT (.lf 38982641 38982641) (.lf 49229464 49229464)) (.spT (.lf 38979838 38979838) (.lf 49225924 49225924))) (.spC (.spT (.lf 38977969 38977969) (.lf 49223564 49223564)) (.spT (.lf 38977035 38977035) (.lf 49222384 49222384))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0c_sub_206_p0 c4_B0c_sub_206_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0c_sub_206_p2 c4_B0c_sub_206_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0c_sub_206_p4 c4_B0c_sub_206_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0c_sub_206_p6 c4_B0c_sub_206_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14655179 14655179) (.lf 15920736 15935412)) (.spT (.lf 14654498 14654498) (.lf 15920736 15935412))) (.lf 21062773 21062773)) (.spT (.spC (.spT (.lf 14653839 14653839) (.lf 15920733 15935409)) (.spT (.lf 14653202 14653202) (.lf 15920733 15935409))) (.lf 21060879 21060879))) (.spC (.spT (.lf 26189123 26189123) (.lf 28716943 28740644)) (.spT (.lf 26186767 26186767) (.lf 28716943 28740644)))) (.spT (.spC (.spT (.spC (.spT (.lf 14652587 14652587) (.lf 15920733 15934166)) (.spT (.lf 14651994 14651994) (.lf 15920733 15934166))) (.lf 21059110 21059110)) (.spT (.spC (.spT (.lf 14651423 14651423) (.lf 15920733 15932910)) (.spT (.lf 14650874 14650874) (.lf 15912963 15925140))) (.lf 21057469 21057469))) (.spC (.spT (.lf 26184569 26184569) (.lf 28716943 28743142)) (.spT (.lf 26182528 26182528) (.lf 28716943 28743142))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14650347 14650347) (.lf 15912963 15925140)) (.spT (.lf 14649842 14649842) (.lf 15912963 15925140))) (.lf 21055954 21055954)) (.spT (.spC (.spT (.lf 14649359 14649359) (.lf 15912963 15925140)) (.spT (.lf 14648898 14648898) (.lf 15912963 15925140))) (.lf 21054565 21054565))) (.spC (.spT (.lf 26180644 26180644) (.lf 28716943 28729120)) (.spT (.lf 26178918 26178918) (.lf 28716943 28729120)))) (.spT (.spC (.spT (.spC (.spT (.lf 14648459 14648459) (.lf 15912963 15925140)) (.spT (.lf 14648041 14648041) (.lf 15912963 15925140))) (.lf 21053303 21053303)) (.spT (.spC (.spT (.lf 14647646 14647646) (.lf 15912963 15925140)) (.spT (.lf 14647273 14647273) (.lf 15912963 15925140))) (.lf 21052168 21052168))) (.spC (.spT (.lf 26177348 26177348) (.lf 28716936 28729113)) (.spT (.lf 26175936 26175936) (.lf 28716936 28729113)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14646922 14646922) (.lf 15912966 15925144)) (.spT (.lf 14646593 14646593) (.lf 15912966 15917374))) (.lf 21051158 21051158)) (.spT (.spC (.spT (.lf 14646286 14646286) (.lf 15912966 15923893)) (.spT (.lf 14646000 14646000) (.lf 15912966 15916123))) (.lf 21050275 21050275))) (.spC (.spT (.lf 26174681 26174681) (.lf 28716943 28729120)) (.spT (.lf 26173583 26173583) (.lf 28716943 28729120)))) (.spT (.spC (.spT (.spC (.spT (.lf 14645737 14645737) (.lf 15912966 15916123)) (.spT (.lf 14645496 14645496) (.lf 15912966 15916123))) (.lf 21049518 21049518)) (.spT (.spC (.spT (.lf 14645276 14645276) (.lf 15912966 15916123)) (.spT (.lf 14645079 14645079) (.lf 15912966 15916123))) (.lf 21048887 21048887))) (.spC (.spT (.lf 26172642 26172642) (.lf 28702927 28715105)) (.spT (.lf 26171858 26171858) (.lf 28702927 28715105))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14644903 14644903) (.lf 15912966 15916123)) (.spT (.lf 14644750 14644750) (.lf 15912966 15916123))) (.lf 21048383 21048383)) (.spT (.spC (.spT (.lf 14644618 14644618) (.lf 15912966 15916123)) (.spT (.lf 14644508 14644508) (.lf 15912966 15916123))) (.lf 21048005 21048005))) (.spC (.spT (.lf 26171230 26171230) (.lf 28716943 28715105)) (.spT (.lf 26170760 26170760) (.lf 28716943 28715105)))) (.spT (.spC (.spT (.spC (.spT (.lf 14644421 14644421) (.lf 15912966 15913626)) (.spT (.lf 14644355 14644355) (.lf 15912966 15913626))) (.lf 21047752 21047752)) (.spT (.spC (.spT (.lf 14644311 14644311) (.lf 15912966 15913626)) (.spT (.lf 14644289 14644289) (.lf 15912966 15913626))) (.lf 21047626 21047626))) (.spC (.spT (.lf 26170446 26170446) (.lf 28716943 28717602)) (.spT (.lf 26170289 26170289) (.lf 28716943 28717602)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40973200 40973200) (.lf 51743253 51743253)) (.spT (.lf 40907200 40907200) (.lf 51659905 51659905))) (.spC (.spT (.lf 40842490 40842490) (.lf 51578185 51578185)) (.spT (.lf 40779055 40779055) (.lf 51498076 51498076)))) (.spC (.spC (.spT (.lf 40716884 40716884) (.lf 51419563 51419563)) (.spT (.lf 40655963 40655963) (.lf 51342629 51342629))) (.spC (.spT (.lf 40596282 40596282) (.lf 51267261 51267261)) (.spT (.lf 40537829 40537829) (.lf 51193442 51193442))))) (.spC (.spC (.spC (.spT (.lf 40480591 40480591) (.lf 51121159 51121159)) (.spT (.lf 40424559 40424559) (.lf 51050398 51050398))) (.spC (.spT (.lf 40369720 40369720) (.lf 50981145 50981145)) (.spT (.lf 40316066 40316066) (.lf 50913388 50913388)))) (.spC (.spC (.spT (.lf 40263585 40263585) (.lf 50847112 50847112)) (.spT (.lf 40212268 40212268) (.lf 50782306 50782306))) (.spC (.spT (.lf 40162104 40162104) (.lf 50718956 50718956)) (.spT (.lf 40113086 40113086) (.lf 50657053 50657053)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40065202 40065202) (.lf 50596583 50596583)) (.spT (.lf 40018445 40018445) (.lf 50537536 50537536))) (.spC (.spT (.lf 39972806 39972806) (.lf 50479900 50479900)) (.spT (.lf 39928276 39928276) (.lf 50423665 50423665)))) (.spC (.spC (.spT (.lf 39884848 39884848) (.lf 50368821 50368821)) (.spT (.lf 39842513 39842513) (.lf 50315358 50315358))) (.spC (.spT (.lf 39801263 39801263) (.lf 50263266 50263266)) (.spT (.lf 39761091 39761091) (.lf 50212535 50212535))))) (.spC (.spC (.spC (.spT (.lf 39721990 39721990) (.lf 50163156 50163156)) (.spT (.lf 39683953 39683953) (.lf 50115120 50115120))) (.spC (.spT (.lf 39646973 39646973) (.lf 50068420 50068420)) (.spT (.lf 39611043 39611043) (.lf 50023045 50023045)))) (.spC (.spC (.spT (.lf 39576157 39576157) (.lf 49978989 49978989)) (.spT (.lf 39542308 39542308) (.lf 49936243 49936243))) (.spC (.spT (.lf 39509492 39509492) (.lf 49894800 49894800)) (.spT (.lf 39477701 39477701) (.lf 49854653 49854653))))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39446930 39446930) (.lf 49815794 49815794)) (.spT (.lf 39417174 39417174) (.lf 49778217 49778217))) (.spC (.spT (.lf 39388428 39388428) (.lf 49741915 49741915)) (.spT (.lf 39360687 39360687) (.lf 49706881 49706881)))) (.spC (.spC (.spT (.lf 39333945 39333945) (.lf 49673111 49673111)) (.spT (.lf 39308199 39308199) (.lf 49640596 49640596))) (.spC (.spT (.lf 39283443 39283443) (.lf 49609333 49609333)) (.spT (.lf 39259673 39259673) (.lf 49579316 49579316))))) (.spC (.spC (.spC (.spT (.lf 39236886 39236886) (.lf 49550539 49550539)) (.spT (.lf 39215078 39215078) (.lf 49522998 49522998))) (.spC (.spT (.lf 39194244 39194244) (.lf 49496688 49496688)) (.spT (.lf 39174381 39174381) (.lf 49471604 49471604)))) (.spC (.spC (.spT (.lf 39155485 39155485) (.lf 49447742 49447742)) (.spT (.lf 39137555 39137555) (.lf 49425098 49425098))) (.spC (.spT (.lf 39120585 39120585) (.lf 49403668 49403668)) (.spT (.lf 39104574 39104574) (.lf 49383448 49383448)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39089519 39089519) (.lf 49364436 49364436)) (.spT (.lf 39075417 39075417) (.lf 49346627 49346627))) (.spC (.spT (.lf 39062266 39062266) (.lf 49330019 49330019)) (.spT (.lf 39050064 39050064) (.lf 49314609 49314609)))) (.spC (.spC (.spT (.lf 39038808 39038808) (.lf 49300394 49300394)) (.spT (.lf 39028496 39028496) (.lf 49287373 49287373))) (.spC (.spT (.lf 39019128 39019128) (.lf 49275542 49275542)) (.spT (.lf 39010701 39010701) (.lf 49264899 49264899))))) (.spC (.spC (.spC (.spT (.lf 39003214 39003214) (.lf 49255444 49255444)) (.spT (.lf 38996665 38996665) (.lf 49247174 49247174))) (.spC (.spT (.lf 38991054 38991054) (.lf 49240088 49240088)) (.spT (.lf 38986380 38986380) (.lf 49234185 49234185)))) (.spC (.spC (.spT (.lf 38982641 38982641) (.lf 49229464 49229464)) (.spT (.lf 38979838 38979838) (.lf 49225924 49225924))) (.spC (.spT (.lf 38977969 38977969) (.lf 49223564 49223564)) (.spT (.lf 38977035 38977035) (.lf 49222384 49222384))))))) = true) :=
  ⟨c4_B0c_sub_203, c4_B0c_sub_204, c4_B0c_sub_205, c4_B0c_sub_206⟩
