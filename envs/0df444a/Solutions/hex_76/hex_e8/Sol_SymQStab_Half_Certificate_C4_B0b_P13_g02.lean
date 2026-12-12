-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P13_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:15:24.158505+00:00
-- url     : https://prove2.me/submissions/3019cf05-a9e9-4110-8ff7-33b867387609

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

private theorem c4_B0b_sub_215_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14581877 14581877) (.lf 15848778 15860663)) (.spT (.lf 14581199 14581199) (.lf 15848778 15860663))) (.lf 20957422 20957422)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14580544 14580544) (.lf 15848774 15852924)) (.spT (.lf 14579910 14579910) (.lf 15848774 15852924))) (.lf 20955536 20955536)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26058130 26058130) (.lf 28587147 28612991)) (.spT (.lf 26055786 26055786) (.lf 28587147 28599032))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14579298 14579298) (.lf 15848774 15852924)) (.spT (.lf 14578708 14578708) (.lf 15848774 15852924))) (.lf 20953777 20953777)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14578139 14578139) (.lf 15848774 15852924)) (.spT (.lf 14577593 14577593) (.lf 15848774 15852924))) (.lf 20952144 20952144)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26053599 26053599) (.lf 28587147 28599032)) (.spT (.lf 26051568 26051568) (.lf 28587147 28599032))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14577069 14577069) (.lf 15848774 15852924)) (.spT (.lf 14576566 14576566) (.lf 15848774 15852924))) (.lf 20950636 20950636)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14576086 14576086) (.lf 15848774 15852924)) (.spT (.lf 14575627 14575627) (.lf 15841039 15845189))) (.lf 20949255 20949255)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26049694 26049694) (.lf 28587141 28599025)) (.spT (.lf 26047976 26047976) (.lf 28587141 28599025))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14575190 14575190) (.lf 15841039 15851679)) (.spT (.lf 14574775 14574775) (.lf 15841039 15851679))) (.lf 20947999 20947999)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14574382 14574382) (.lf 15841039 15843944)) (.spT (.lf 14574011 14574011) (.lf 15841039 15843944))) (.lf 20946869 20946869)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_215_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26046415 26046415) (.lf 28587141 28599025)) (.spT (.lf 26045009 26045009) (.lf 28587141 28599025))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_215 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14581877 14581877) (.lf 15848778 15860663)) (.spT (.lf 14581199 14581199) (.lf 15848778 15860663))) (.lf 20957422 20957422)) (.spT (.spC (.spT (.lf 14580544 14580544) (.lf 15848774 15852924)) (.spT (.lf 14579910 14579910) (.lf 15848774 15852924))) (.lf 20955536 20955536))) (.spC (.spT (.lf 26058130 26058130) (.lf 28587147 28612991)) (.spT (.lf 26055786 26055786) (.lf 28587147 28599032)))) (.spT (.spC (.spT (.spC (.spT (.lf 14579298 14579298) (.lf 15848774 15852924)) (.spT (.lf 14578708 14578708) (.lf 15848774 15852924))) (.lf 20953777 20953777)) (.spT (.spC (.spT (.lf 14578139 14578139) (.lf 15848774 15852924)) (.spT (.lf 14577593 14577593) (.lf 15848774 15852924))) (.lf 20952144 20952144))) (.spC (.spT (.lf 26053599 26053599) (.lf 28587147 28599032)) (.spT (.lf 26051568 26051568) (.lf 28587147 28599032))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14577069 14577069) (.lf 15848774 15852924)) (.spT (.lf 14576566 14576566) (.lf 15848774 15852924))) (.lf 20950636 20950636)) (.spT (.spC (.spT (.lf 14576086 14576086) (.lf 15848774 15852924)) (.spT (.lf 14575627 14575627) (.lf 15841039 15845189))) (.lf 20949255 20949255))) (.spC (.spT (.lf 26049694 26049694) (.lf 28587141 28599025)) (.spT (.lf 26047976 26047976) (.lf 28587141 28599025)))) (.spT (.spC (.spT (.spC (.spT (.lf 14575190 14575190) (.lf 15841039 15851679)) (.spT (.lf 14574775 14574775) (.lf 15841039 15851679))) (.lf 20947999 20947999)) (.spT (.spC (.spT (.lf 14574382 14574382) (.lf 15841039 15843944)) (.spT (.lf 14574011 14574011) (.lf 15841039 15843944))) (.lf 20946869 20946869))) (.spC (.spT (.lf 26046415 26046415) (.lf 28587141 28599025)) (.spT (.lf 26045009 26045009) (.lf 28587141 28599025)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩) (by decide +kernel) c4_B0b_sub_215_p0 c4_B0b_sub_215_p1) c4_B0b_sub_215_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩) (by decide +kernel) c4_B0b_sub_215_p3 c4_B0b_sub_215_p4) c4_B0b_sub_215_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩) (by decide +kernel) c4_B0b_sub_215_p6 c4_B0b_sub_215_p7) c4_B0b_sub_215_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩) (by decide +kernel) c4_B0b_sub_215_p9 c4_B0b_sub_215_p10) c4_B0b_sub_215_p11)))

private theorem c4_B0b_sub_216_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14573661 14573661) (.lf 15841043 15843948)) (.spT (.lf 14573334 14573334) (.lf 15841043 15843948))) (.lf 20945865 20945865)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14573028 14573028) (.lf 15841043 15843948)) (.spT (.lf 14572744 14572744) (.lf 15841043 15843948))) (.lf 20944986 20944986)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26043761 26043761) (.lf 28573196 28585080)) (.spT (.lf 26042668 26042668) (.lf 28573196 28585080))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14572482 14572482) (.lf 15841043 15841462)) (.spT (.lf 14572242 14572242) (.lf 15841043 15841462))) (.lf 20944233 20944233)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14572024 14572024) (.lf 15841043 15841462)) (.spT (.lf 14571827 14571827) (.lf 15841043 15841462))) (.lf 20943605 20943605)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26041732 26041732) (.lf 28587147 28587566)) (.spT (.lf 26040951 26040951) (.lf 28587147 28587566))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14571652 14571652) (.lf 15841043 15841462)) (.spT (.lf 14571500 14571500) (.lf 15841043 15841462))) (.lf 20943103 20943103)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14571369 14571369) (.lf 15841043 15841462)) (.spT (.lf 14571260 14571260) (.lf 15841043 15841462))) (.lf 20942727 20942727)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26040327 26040327) (.lf 28587147 28587566)) (.spT (.lf 26039859 26039859) (.lf 28587147 28587566))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14571172 14571172) (.lf 15841043 15841462)) (.spT (.lf 14571107 14571107) (.lf 15841043 15841462))) (.lf 20942476 20942476)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14571063 14571063) (.lf 15841043 15841462)) (.spT (.lf 14571041 14571041) (.lf 15841043 15841462))) (.lf 20942350 20942350)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_216_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26039547 26039547) (.lf 28587147 28587566)) (.spT (.lf 26039391 26039391) (.lf 28587147 28587566))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_216 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14573661 14573661) (.lf 15841043 15843948)) (.spT (.lf 14573334 14573334) (.lf 15841043 15843948))) (.lf 20945865 20945865)) (.spT (.spC (.spT (.lf 14573028 14573028) (.lf 15841043 15843948)) (.spT (.lf 14572744 14572744) (.lf 15841043 15843948))) (.lf 20944986 20944986))) (.spC (.spT (.lf 26043761 26043761) (.lf 28573196 28585080)) (.spT (.lf 26042668 26042668) (.lf 28573196 28585080)))) (.spT (.spC (.spT (.spC (.spT (.lf 14572482 14572482) (.lf 15841043 15841462)) (.spT (.lf 14572242 14572242) (.lf 15841043 15841462))) (.lf 20944233 20944233)) (.spT (.spC (.spT (.lf 14572024 14572024) (.lf 15841043 15841462)) (.spT (.lf 14571827 14571827) (.lf 15841043 15841462))) (.lf 20943605 20943605))) (.spC (.spT (.lf 26041732 26041732) (.lf 28587147 28587566)) (.spT (.lf 26040951 26040951) (.lf 28587147 28587566))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14571652 14571652) (.lf 15841043 15841462)) (.spT (.lf 14571500 14571500) (.lf 15841043 15841462))) (.lf 20943103 20943103)) (.spT (.spC (.spT (.lf 14571369 14571369) (.lf 15841043 15841462)) (.spT (.lf 14571260 14571260) (.lf 15841043 15841462))) (.lf 20942727 20942727))) (.spC (.spT (.lf 26040327 26040327) (.lf 28587147 28587566)) (.spT (.lf 26039859 26039859) (.lf 28587147 28587566)))) (.spT (.spC (.spT (.spC (.spT (.lf 14571172 14571172) (.lf 15841043 15841462)) (.spT (.lf 14571107 14571107) (.lf 15841043 15841462))) (.lf 20942476 20942476)) (.spT (.spC (.spT (.lf 14571063 14571063) (.lf 15841043 15841462)) (.spT (.lf 14571041 14571041) (.lf 15841043 15841462))) (.lf 20942350 20942350))) (.spC (.spT (.lf 26039547 26039547) (.lf 28587147 28587566)) (.spT (.lf 26039391 26039391) (.lf 28587147 28587566)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩) (by decide +kernel) c4_B0b_sub_216_p0 c4_B0b_sub_216_p1) c4_B0b_sub_216_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩) (by decide +kernel) c4_B0b_sub_216_p3 c4_B0b_sub_216_p4) c4_B0b_sub_216_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩) (by decide +kernel) c4_B0b_sub_216_p6 c4_B0b_sub_216_p7) c4_B0b_sub_216_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩) (by decide +kernel) c4_B0b_sub_216_p9 c4_B0b_sub_216_p10) c4_B0b_sub_216_p11)))

private theorem c4_B0b_sub_217_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40768260 40768260) (.lf 51484444 51484444)) (.spT (.lf 40702591 40702591) (.lf 51401513 51401513))) (.spC (.spT (.lf 40638204 40638204) (.lf 51320202 51320202)) (.spT (.lf 40575087 40575087) (.lf 51240493 51240493)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40513226 40513226) (.lf 51162373 51162373)) (.spT (.lf 40452611 40452611) (.lf 51085824 51085824))) (.spC (.spT (.lf 40393228 40393228) (.lf 51010832 51010832)) (.spT (.lf 40335067 40335067) (.lf 50937383 50937383)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40278115 40278115) (.lf 50865462 50865462)) (.spT (.lf 40222363 40222363) (.lf 50795055 50795055))) (.spC (.spT (.lf 40167799 40167799) (.lf 50726148 50726148)) (.spT (.lf 40114413 40114413) (.lf 50658729 50658729)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40062195 40062195) (.lf 50592785 50592785)) (.spT (.lf 40011134 40011134) (.lf 50528303 50528303))) (.spC (.spT (.lf 39961222 39961222) (.lf 50465271 50465271)) (.spT (.lf 39912448 39912448) (.lf 50403677 50403677)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39864804 39864804) (.lf 50343509 50343509)) (.spT (.lf 39818281 39818281) (.lf 50284757 50284757))) (.spC (.spT (.lf 39772870 39772870) (.lf 50227410 50227410)) (.spT (.lf 39728563 39728563) (.lf 50171457 50171457)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39685352 39685352) (.lf 50116887 50116887)) (.spT (.lf 39643229 39643229) (.lf 50063691 50063691))) (.spC (.spT (.lf 39602185 39602185) (.lf 50011859 50011859)) (.spT (.lf 39562214 39562214) (.lf 49961382 49961382)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39523309 39523309) (.lf 49912250 49912250)) (.spT (.lf 39485462 39485462) (.lf 49864455 49864455))) (.spC (.spT (.lf 39448667 39448667) (.lf 49817988 49817988)) (.spT (.lf 39412917 39412917) (.lf 49772840 49772840)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_217_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39378205 39378205) (.lf 49729004 49729004)) (.spT (.lf 39344526 39344526) (.lf 49686472 49686472))) (.spC (.spT (.lf 39311873 39311873) (.lf 49645237 49645237)) (.spT (.lf 39280241 39280241) (.lf 49605290 49605290)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_217 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40768260 40768260) (.lf 51484444 51484444)) (.spT (.lf 40702591 40702591) (.lf 51401513 51401513))) (.spC (.spT (.lf 40638204 40638204) (.lf 51320202 51320202)) (.spT (.lf 40575087 40575087) (.lf 51240493 51240493)))) (.spC (.spC (.spT (.lf 40513226 40513226) (.lf 51162373 51162373)) (.spT (.lf 40452611 40452611) (.lf 51085824 51085824))) (.spC (.spT (.lf 40393228 40393228) (.lf 51010832 51010832)) (.spT (.lf 40335067 40335067) (.lf 50937383 50937383))))) (.spC (.spC (.spC (.spT (.lf 40278115 40278115) (.lf 50865462 50865462)) (.spT (.lf 40222363 40222363) (.lf 50795055 50795055))) (.spC (.spT (.lf 40167799 40167799) (.lf 50726148 50726148)) (.spT (.lf 40114413 40114413) (.lf 50658729 50658729)))) (.spC (.spC (.spT (.lf 40062195 40062195) (.lf 50592785 50592785)) (.spT (.lf 40011134 40011134) (.lf 50528303 50528303))) (.spC (.spT (.lf 39961222 39961222) (.lf 50465271 50465271)) (.spT (.lf 39912448 39912448) (.lf 50403677 50403677)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39864804 39864804) (.lf 50343509 50343509)) (.spT (.lf 39818281 39818281) (.lf 50284757 50284757))) (.spC (.spT (.lf 39772870 39772870) (.lf 50227410 50227410)) (.spT (.lf 39728563 39728563) (.lf 50171457 50171457)))) (.spC (.spC (.spT (.lf 39685352 39685352) (.lf 50116887 50116887)) (.spT (.lf 39643229 39643229) (.lf 50063691 50063691))) (.spC (.spT (.lf 39602185 39602185) (.lf 50011859 50011859)) (.spT (.lf 39562214 39562214) (.lf 49961382 49961382))))) (.spC (.spC (.spC (.spT (.lf 39523309 39523309) (.lf 49912250 49912250)) (.spT (.lf 39485462 39485462) (.lf 49864455 49864455))) (.spC (.spT (.lf 39448667 39448667) (.lf 49817988 49817988)) (.spT (.lf 39412917 39412917) (.lf 49772840 49772840)))) (.spC (.spC (.spT (.lf 39378205 39378205) (.lf 49729004 49729004)) (.spT (.lf 39344526 39344526) (.lf 49686472 49686472))) (.spC (.spT (.lf 39311873 39311873) (.lf 49645237 49645237)) (.spT (.lf 39280241 39280241) (.lf 49605290 49605290))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0b_sub_217_p0 c4_B0b_sub_217_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0b_sub_217_p2 c4_B0b_sub_217_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0b_sub_217_p4 c4_B0b_sub_217_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0b_sub_217_p6 c4_B0b_sub_217_p7)))

private theorem c4_B0b_sub_218_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39249625 39249625) (.lf 49566626 49566626)) (.spT (.lf 39220018 39220018) (.lf 49529237 49529237))) (.spC (.spT (.lf 39191415 39191415) (.lf 49493116 49493116)) (.spT (.lf 39163813 39163813) (.lf 49458258 49458258)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39137205 39137205) (.lf 49424656 49424656)) (.spT (.lf 39111587 39111587) (.lf 49392304 49392304))) (.spC (.spT (.lf 39086955 39086955) (.lf 49361198 49361198)) (.spT (.lf 39063305 39063305) (.lf 49331331 49331331)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39040632 39040632) (.lf 49302698 49302698)) (.spT (.lf 39018932 39018932) (.lf 49275294 49275294))) (.spC (.spT (.lf 38998202 38998202) (.lf 49249115 49249115)) (.spT (.lf 38978439 38978439) (.lf 49224157 49224157)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38959638 38959638) (.lf 49200414 49200414)) (.spT (.lf 38941797 38941797) (.lf 49177883 49177883))) (.spC (.spT (.lf 38924912 38924912) (.lf 49156561 49156561)) (.spT (.lf 38908981 38908981) (.lf 49136442 49136442)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38894001 38894001) (.lf 49117525 49117525)) (.spT (.lf 38879970 38879970) (.lf 49099805 49099805))) (.spC (.spT (.lf 38866885 38866885) (.lf 49083280 49083280)) (.spT (.lf 38854743 38854743) (.lf 49067947 49067947)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38843543 38843543) (.lf 49053804 49053804)) (.spT (.lf 38833284 38833284) (.lf 49040847 49040847))) (.spC (.spT (.lf 38823962 38823962) (.lf 49029075 49029075)) (.spT (.lf 38815577 38815577) (.lf 49018486 49018486)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38808127 38808127) (.lf 49009079 49009079)) (.spT (.lf 38801612 38801612) (.lf 49000850 49000850))) (.spC (.spT (.lf 38796029 38796029) (.lf 48993800 48993800)) (.spT (.lf 38791378 38791378) (.lf 48987926 48987926)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_218_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38787658 38787658) (.lf 48983228 48983228)) (.spT (.lf 38784869 38784869) (.lf 48979706 48979706))) (.spC (.spT (.lf 38783009 38783009) (.lf 48977358 48977358)) (.spT (.lf 38782080 38782080) (.lf 48976184 48976184)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_218 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39249625 39249625) (.lf 49566626 49566626)) (.spT (.lf 39220018 39220018) (.lf 49529237 49529237))) (.spC (.spT (.lf 39191415 39191415) (.lf 49493116 49493116)) (.spT (.lf 39163813 39163813) (.lf 49458258 49458258)))) (.spC (.spC (.spT (.lf 39137205 39137205) (.lf 49424656 49424656)) (.spT (.lf 39111587 39111587) (.lf 49392304 49392304))) (.spC (.spT (.lf 39086955 39086955) (.lf 49361198 49361198)) (.spT (.lf 39063305 39063305) (.lf 49331331 49331331))))) (.spC (.spC (.spC (.spT (.lf 39040632 39040632) (.lf 49302698 49302698)) (.spT (.lf 39018932 39018932) (.lf 49275294 49275294))) (.spC (.spT (.lf 38998202 38998202) (.lf 49249115 49249115)) (.spT (.lf 38978439 38978439) (.lf 49224157 49224157)))) (.spC (.spC (.spT (.lf 38959638 38959638) (.lf 49200414 49200414)) (.spT (.lf 38941797 38941797) (.lf 49177883 49177883))) (.spC (.spT (.lf 38924912 38924912) (.lf 49156561 49156561)) (.spT (.lf 38908981 38908981) (.lf 49136442 49136442)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38894001 38894001) (.lf 49117525 49117525)) (.spT (.lf 38879970 38879970) (.lf 49099805 49099805))) (.spC (.spT (.lf 38866885 38866885) (.lf 49083280 49083280)) (.spT (.lf 38854743 38854743) (.lf 49067947 49067947)))) (.spC (.spC (.spT (.lf 38843543 38843543) (.lf 49053804 49053804)) (.spT (.lf 38833284 38833284) (.lf 49040847 49040847))) (.spC (.spT (.lf 38823962 38823962) (.lf 49029075 49029075)) (.spT (.lf 38815577 38815577) (.lf 49018486 49018486))))) (.spC (.spC (.spC (.spT (.lf 38808127 38808127) (.lf 49009079 49009079)) (.spT (.lf 38801612 38801612) (.lf 49000850 49000850))) (.spC (.spT (.lf 38796029 38796029) (.lf 48993800 48993800)) (.spT (.lf 38791378 38791378) (.lf 48987926 48987926)))) (.spC (.spC (.spT (.lf 38787658 38787658) (.lf 48983228 48983228)) (.spT (.lf 38784869 38784869) (.lf 48979706 48979706))) (.spC (.spT (.lf 38783009 38783009) (.lf 48977358 48977358)) (.spT (.lf 38782080 38782080) (.lf 48976184 48976184))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0b_sub_218_p0 c4_B0b_sub_218_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0b_sub_218_p2 c4_B0b_sub_218_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0b_sub_218_p4 c4_B0b_sub_218_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0b_sub_218_p6 c4_B0b_sub_218_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14581877 14581877) (.lf 15848778 15860663)) (.spT (.lf 14581199 14581199) (.lf 15848778 15860663))) (.lf 20957422 20957422)) (.spT (.spC (.spT (.lf 14580544 14580544) (.lf 15848774 15852924)) (.spT (.lf 14579910 14579910) (.lf 15848774 15852924))) (.lf 20955536 20955536))) (.spC (.spT (.lf 26058130 26058130) (.lf 28587147 28612991)) (.spT (.lf 26055786 26055786) (.lf 28587147 28599032)))) (.spT (.spC (.spT (.spC (.spT (.lf 14579298 14579298) (.lf 15848774 15852924)) (.spT (.lf 14578708 14578708) (.lf 15848774 15852924))) (.lf 20953777 20953777)) (.spT (.spC (.spT (.lf 14578139 14578139) (.lf 15848774 15852924)) (.spT (.lf 14577593 14577593) (.lf 15848774 15852924))) (.lf 20952144 20952144))) (.spC (.spT (.lf 26053599 26053599) (.lf 28587147 28599032)) (.spT (.lf 26051568 26051568) (.lf 28587147 28599032))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14577069 14577069) (.lf 15848774 15852924)) (.spT (.lf 14576566 14576566) (.lf 15848774 15852924))) (.lf 20950636 20950636)) (.spT (.spC (.spT (.lf 14576086 14576086) (.lf 15848774 15852924)) (.spT (.lf 14575627 14575627) (.lf 15841039 15845189))) (.lf 20949255 20949255))) (.spC (.spT (.lf 26049694 26049694) (.lf 28587141 28599025)) (.spT (.lf 26047976 26047976) (.lf 28587141 28599025)))) (.spT (.spC (.spT (.spC (.spT (.lf 14575190 14575190) (.lf 15841039 15851679)) (.spT (.lf 14574775 14574775) (.lf 15841039 15851679))) (.lf 20947999 20947999)) (.spT (.spC (.spT (.lf 14574382 14574382) (.lf 15841039 15843944)) (.spT (.lf 14574011 14574011) (.lf 15841039 15843944))) (.lf 20946869 20946869))) (.spC (.spT (.lf 26046415 26046415) (.lf 28587141 28599025)) (.spT (.lf 26045009 26045009) (.lf 28587141 28599025)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14573661 14573661) (.lf 15841043 15843948)) (.spT (.lf 14573334 14573334) (.lf 15841043 15843948))) (.lf 20945865 20945865)) (.spT (.spC (.spT (.lf 14573028 14573028) (.lf 15841043 15843948)) (.spT (.lf 14572744 14572744) (.lf 15841043 15843948))) (.lf 20944986 20944986))) (.spC (.spT (.lf 26043761 26043761) (.lf 28573196 28585080)) (.spT (.lf 26042668 26042668) (.lf 28573196 28585080)))) (.spT (.spC (.spT (.spC (.spT (.lf 14572482 14572482) (.lf 15841043 15841462)) (.spT (.lf 14572242 14572242) (.lf 15841043 15841462))) (.lf 20944233 20944233)) (.spT (.spC (.spT (.lf 14572024 14572024) (.lf 15841043 15841462)) (.spT (.lf 14571827 14571827) (.lf 15841043 15841462))) (.lf 20943605 20943605))) (.spC (.spT (.lf 26041732 26041732) (.lf 28587147 28587566)) (.spT (.lf 26040951 26040951) (.lf 28587147 28587566))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14571652 14571652) (.lf 15841043 15841462)) (.spT (.lf 14571500 14571500) (.lf 15841043 15841462))) (.lf 20943103 20943103)) (.spT (.spC (.spT (.lf 14571369 14571369) (.lf 15841043 15841462)) (.spT (.lf 14571260 14571260) (.lf 15841043 15841462))) (.lf 20942727 20942727))) (.spC (.spT (.lf 26040327 26040327) (.lf 28587147 28587566)) (.spT (.lf 26039859 26039859) (.lf 28587147 28587566)))) (.spT (.spC (.spT (.spC (.spT (.lf 14571172 14571172) (.lf 15841043 15841462)) (.spT (.lf 14571107 14571107) (.lf 15841043 15841462))) (.lf 20942476 20942476)) (.spT (.spC (.spT (.lf 14571063 14571063) (.lf 15841043 15841462)) (.spT (.lf 14571041 14571041) (.lf 15841043 15841462))) (.lf 20942350 20942350))) (.spC (.spT (.lf 26039547 26039547) (.lf 28587147 28587566)) (.spT (.lf 26039391 26039391) (.lf 28587147 28587566)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40768260 40768260) (.lf 51484444 51484444)) (.spT (.lf 40702591 40702591) (.lf 51401513 51401513))) (.spC (.spT (.lf 40638204 40638204) (.lf 51320202 51320202)) (.spT (.lf 40575087 40575087) (.lf 51240493 51240493)))) (.spC (.spC (.spT (.lf 40513226 40513226) (.lf 51162373 51162373)) (.spT (.lf 40452611 40452611) (.lf 51085824 51085824))) (.spC (.spT (.lf 40393228 40393228) (.lf 51010832 51010832)) (.spT (.lf 40335067 40335067) (.lf 50937383 50937383))))) (.spC (.spC (.spC (.spT (.lf 40278115 40278115) (.lf 50865462 50865462)) (.spT (.lf 40222363 40222363) (.lf 50795055 50795055))) (.spC (.spT (.lf 40167799 40167799) (.lf 50726148 50726148)) (.spT (.lf 40114413 40114413) (.lf 50658729 50658729)))) (.spC (.spC (.spT (.lf 40062195 40062195) (.lf 50592785 50592785)) (.spT (.lf 40011134 40011134) (.lf 50528303 50528303))) (.spC (.spT (.lf 39961222 39961222) (.lf 50465271 50465271)) (.spT (.lf 39912448 39912448) (.lf 50403677 50403677)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39864804 39864804) (.lf 50343509 50343509)) (.spT (.lf 39818281 39818281) (.lf 50284757 50284757))) (.spC (.spT (.lf 39772870 39772870) (.lf 50227410 50227410)) (.spT (.lf 39728563 39728563) (.lf 50171457 50171457)))) (.spC (.spC (.spT (.lf 39685352 39685352) (.lf 50116887 50116887)) (.spT (.lf 39643229 39643229) (.lf 50063691 50063691))) (.spC (.spT (.lf 39602185 39602185) (.lf 50011859 50011859)) (.spT (.lf 39562214 39562214) (.lf 49961382 49961382))))) (.spC (.spC (.spC (.spT (.lf 39523309 39523309) (.lf 49912250 49912250)) (.spT (.lf 39485462 39485462) (.lf 49864455 49864455))) (.spC (.spT (.lf 39448667 39448667) (.lf 49817988 49817988)) (.spT (.lf 39412917 39412917) (.lf 49772840 49772840)))) (.spC (.spC (.spT (.lf 39378205 39378205) (.lf 49729004 49729004)) (.spT (.lf 39344526 39344526) (.lf 49686472 49686472))) (.spC (.spT (.lf 39311873 39311873) (.lf 49645237 49645237)) (.spT (.lf 39280241 39280241) (.lf 49605290 49605290))))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39249625 39249625) (.lf 49566626 49566626)) (.spT (.lf 39220018 39220018) (.lf 49529237 49529237))) (.spC (.spT (.lf 39191415 39191415) (.lf 49493116 49493116)) (.spT (.lf 39163813 39163813) (.lf 49458258 49458258)))) (.spC (.spC (.spT (.lf 39137205 39137205) (.lf 49424656 49424656)) (.spT (.lf 39111587 39111587) (.lf 49392304 49392304))) (.spC (.spT (.lf 39086955 39086955) (.lf 49361198 49361198)) (.spT (.lf 39063305 39063305) (.lf 49331331 49331331))))) (.spC (.spC (.spC (.spT (.lf 39040632 39040632) (.lf 49302698 49302698)) (.spT (.lf 39018932 39018932) (.lf 49275294 49275294))) (.spC (.spT (.lf 38998202 38998202) (.lf 49249115 49249115)) (.spT (.lf 38978439 38978439) (.lf 49224157 49224157)))) (.spC (.spC (.spT (.lf 38959638 38959638) (.lf 49200414 49200414)) (.spT (.lf 38941797 38941797) (.lf 49177883 49177883))) (.spC (.spT (.lf 38924912 38924912) (.lf 49156561 49156561)) (.spT (.lf 38908981 38908981) (.lf 49136442 49136442)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38894001 38894001) (.lf 49117525 49117525)) (.spT (.lf 38879970 38879970) (.lf 49099805 49099805))) (.spC (.spT (.lf 38866885 38866885) (.lf 49083280 49083280)) (.spT (.lf 38854743 38854743) (.lf 49067947 49067947)))) (.spC (.spC (.spT (.lf 38843543 38843543) (.lf 49053804 49053804)) (.spT (.lf 38833284 38833284) (.lf 49040847 49040847))) (.spC (.spT (.lf 38823962 38823962) (.lf 49029075 49029075)) (.spT (.lf 38815577 38815577) (.lf 49018486 49018486))))) (.spC (.spC (.spC (.spT (.lf 38808127 38808127) (.lf 49009079 49009079)) (.spT (.lf 38801612 38801612) (.lf 49000850 49000850))) (.spC (.spT (.lf 38796029 38796029) (.lf 48993800 48993800)) (.spT (.lf 38791378 38791378) (.lf 48987926 48987926)))) (.spC (.spC (.spT (.lf 38787658 38787658) (.lf 48983228 48983228)) (.spT (.lf 38784869 38784869) (.lf 48979706 48979706))) (.spC (.spT (.lf 38783009 38783009) (.lf 48977358 48977358)) (.spT (.lf 38782080 38782080) (.lf 48976184 48976184))))))) = true) :=
  ⟨c4_B0b_sub_215, c4_B0b_sub_216, c4_B0b_sub_217, c4_B0b_sub_218⟩
