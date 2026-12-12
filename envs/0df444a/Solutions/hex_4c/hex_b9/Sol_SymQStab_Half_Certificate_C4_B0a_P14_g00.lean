-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P14_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:26.99207+00:00
-- url     : https://prove2.me/submissions/7e6d603b-f5ac-403a-a2ae-66f105fdbe3b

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_214_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15071554 15071554) (.lf 16370018 16409242)) (.spT (.lf 15066257 15066257) (.lf 16362024 16401249))) (.lf 21657892 21657892)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15060988 15060988) (.lf 16362024 16393263)) (.spT (.lf 15055748 15055748) (.lf 16354039 16385278))) (.lf 21642748 21642748)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26929085 26929085) (.lf 29527331 29599517)) (.spT (.lf 26910254 26910254) (.lf 29498510 29570696))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15050535 15050535) (.lf 16346061 16385313)) (.spT (.lf 15045350 15045350) (.lf 16346061 16377331))) (.lf 21627764 21627764)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15040193 15040193) (.lf 16338080 16369358)) (.spT (.lf 15035064 15035064) (.lf 16330106 16361384))) (.lf 21612940 21612940)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26891623 26891623) (.lf 29484120 29556285)) (.spT (.lf 26873191 26873191) (.lf 29469731 29541895))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15029962 15029962) (.lf 16330095 16361403)) (.spT (.lf 15024889 15024889) (.lf 16322125 16353433))) (.lf 21598275 21598275)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15019842 15019842) (.lf 16314159 16345471)) (.spT (.lf 15014823 15014823) (.lf 16314159 16345471))) (.lf 21583769 21583769)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26854958 26854958) (.lf 29440944 29513088)) (.spT (.lf 26836921 26836921) (.lf 29426576 29498720))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15009832 15009832) (.lf 16306193 16337531)) (.spT (.lf 15004868 15004868) (.lf 16298235 16329573))) (.lf 21569421 21569421)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14999931 14999931) (.lf 16298231 16329573)) (.spT (.lf 14995022 14995022) (.lf 16290277 16321619))) (.lf 21555231 21555231)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_214_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26819081 26819081) (.lf 29412208 29484337)) (.spT (.lf 26801437 26801437) (.lf 29383499 29455628))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_214 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15071554 15071554) (.lf 16370018 16409242)) (.spT (.lf 15066257 15066257) (.lf 16362024 16401249))) (.lf 21657892 21657892)) (.spT (.spC (.spT (.lf 15060988 15060988) (.lf 16362024 16393263)) (.spT (.lf 15055748 15055748) (.lf 16354039 16385278))) (.lf 21642748 21642748))) (.spC (.spT (.lf 26929085 26929085) (.lf 29527331 29599517)) (.spT (.lf 26910254 26910254) (.lf 29498510 29570696)))) (.spT (.spC (.spT (.spC (.spT (.lf 15050535 15050535) (.lf 16346061 16385313)) (.spT (.lf 15045350 15045350) (.lf 16346061 16377331))) (.lf 21627764 21627764)) (.spT (.spC (.spT (.lf 15040193 15040193) (.lf 16338080 16369358)) (.spT (.lf 15035064 15035064) (.lf 16330106 16361384))) (.lf 21612940 21612940))) (.spC (.spT (.lf 26891623 26891623) (.lf 29484120 29556285)) (.spT (.lf 26873191 26873191) (.lf 29469731 29541895))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15029962 15029962) (.lf 16330095 16361403)) (.spT (.lf 15024889 15024889) (.lf 16322125 16353433))) (.lf 21598275 21598275)) (.spT (.spC (.spT (.lf 15019842 15019842) (.lf 16314159 16345471)) (.spT (.lf 15014823 15014823) (.lf 16314159 16345471))) (.lf 21583769 21583769))) (.spC (.spT (.lf 26854958 26854958) (.lf 29440944 29513088)) (.spT (.lf 26836921 26836921) (.lf 29426576 29498720)))) (.spT (.spC (.spT (.spC (.spT (.lf 15009832 15009832) (.lf 16306193 16337531)) (.spT (.lf 15004868 15004868) (.lf 16298235 16329573))) (.lf 21569421 21569421)) (.spT (.spC (.spT (.lf 14999931 14999931) (.lf 16298231 16329573)) (.spT (.lf 14995022 14995022) (.lf 16290277 16321619))) (.lf 21555231 21555231))) (.spC (.spT (.lf 26819081 26819081) (.lf 29412208 29484337)) (.spT (.lf 26801437 26801437) (.lf 29383499 29455628)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩) (by decide +kernel) c4_B0a_sub_214_p0 c4_B0a_sub_214_p1) c4_B0a_sub_214_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩) (by decide +kernel) c4_B0a_sub_214_p3 c4_B0a_sub_214_p4) c4_B0a_sub_214_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩) (by decide +kernel) c4_B0a_sub_214_p6 c4_B0a_sub_214_p7) c4_B0a_sub_214_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩) (by decide +kernel) c4_B0a_sub_214_p9 c4_B0a_sub_214_p10) c4_B0a_sub_214_p11)))

private theorem c4_B0a_sub_215_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14990139 14990139) (.lf 16282373 16313704)) (.spT (.lf 14985284 14985284) (.lf 16282373 16313704))) (.lf 21541197 21541197)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14980456 14980456) (.lf 16274426 16304478)) (.spT (.lf 14975655 14975655) (.lf 16266480 16296531))) (.lf 21527318 21527318)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26783987 26783987) (.lf 29369242 29441305)) (.spT (.lf 26766731 26766731) (.lf 29354909 29426971))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14970881 14970881) (.lf 16266480 16295280)) (.spT (.lf 14966134 14966134) (.lf 16258541 16287341))) (.lf 21513595 21513595)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14961414 14961414) (.lf 16250602 16287341)) (.spT (.lf 14956721 14956721) (.lf 16250602 16279406))) (.lf 21500027 21500027)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26749668 26749668) (.lf 29326256 29400850)) (.spT (.lf 26732797 26732797) (.lf 29311936 29386531))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14952054 14952054) (.lf 16242660 16271496)) (.spT (.lf 14947414 14947414) (.lf 16242660 16271496))) (.lf 21486613 21486613)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14942801 14942801) (.lf 16234729 16263569)) (.spT (.lf 14938214 14938214) (.lf 16226805 16255646))) (.lf 21473352 21473352)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26716118 26716118) (.lf 29297610 29357875)) (.spT (.lf 26699630 26699630) (.lf 29283311 29343577))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14933654 14933654) (.lf 16226805 16255659)) (.spT (.lf 14929120 14929120) (.lf 16218886 16247739))) (.lf 21460243 21460243)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14924613 14924613) (.lf 16210967 16239824)) (.spT (.lf 14920132 14920132) (.lf 16210967 16239824))) (.lf 21447287 21447287)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_215_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26683331 26683331) (.lf 29254728 29329264)) (.spT (.lf 26667221 26667221) (.lf 29240444 29300695))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_215 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14990139 14990139) (.lf 16282373 16313704)) (.spT (.lf 14985284 14985284) (.lf 16282373 16313704))) (.lf 21541197 21541197)) (.spT (.spC (.spT (.lf 14980456 14980456) (.lf 16274426 16304478)) (.spT (.lf 14975655 14975655) (.lf 16266480 16296531))) (.lf 21527318 21527318))) (.spC (.spT (.lf 26783987 26783987) (.lf 29369242 29441305)) (.spT (.lf 26766731 26766731) (.lf 29354909 29426971)))) (.spT (.spC (.spT (.spC (.spT (.lf 14970881 14970881) (.lf 16266480 16295280)) (.spT (.lf 14966134 14966134) (.lf 16258541 16287341))) (.lf 21513595 21513595)) (.spT (.spC (.spT (.lf 14961414 14961414) (.lf 16250602 16287341)) (.spT (.lf 14956721 14956721) (.lf 16250602 16279406))) (.lf 21500027 21500027))) (.spC (.spT (.lf 26749668 26749668) (.lf 29326256 29400850)) (.spT (.lf 26732797 26732797) (.lf 29311936 29386531))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14952054 14952054) (.lf 16242660 16271496)) (.spT (.lf 14947414 14947414) (.lf 16242660 16271496))) (.lf 21486613 21486613)) (.spT (.spC (.spT (.lf 14942801 14942801) (.lf 16234729 16263569)) (.spT (.lf 14938214 14938214) (.lf 16226805 16255646))) (.lf 21473352 21473352))) (.spC (.spT (.lf 26716118 26716118) (.lf 29297610 29357875)) (.spT (.lf 26699630 26699630) (.lf 29283311 29343577)))) (.spT (.spC (.spT (.spC (.spT (.lf 14933654 14933654) (.lf 16226805 16255659)) (.spT (.lf 14929120 14929120) (.lf 16218886 16247739))) (.lf 21460243 21460243)) (.spT (.spC (.spT (.lf 14924613 14924613) (.lf 16210967 16239824)) (.spT (.lf 14920132 14920132) (.lf 16210967 16239824))) (.lf 21447287 21447287))) (.spC (.spT (.lf 26683331 26683331) (.lf 29254728 29329264)) (.spT (.lf 26667221 26667221) (.lf 29240444 29300695)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩) (by decide +kernel) c4_B0a_sub_215_p0 c4_B0a_sub_215_p1) c4_B0a_sub_215_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩) (by decide +kernel) c4_B0a_sub_215_p3 c4_B0a_sub_215_p4) c4_B0a_sub_215_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩) (by decide +kernel) c4_B0a_sub_215_p6 c4_B0a_sub_215_p7) c4_B0a_sub_215_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩) (by decide +kernel) c4_B0a_sub_215_p9 c4_B0a_sub_215_p10) c4_B0a_sub_215_p11)))

private theorem c4_B0a_sub_216_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14915677 14915677) (.lf 16203210 16232299)) (.spT (.lf 14911249 14911249) (.lf 16203210 16232299))) (.lf 21434482 21434482)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14906847 14906847) (.lf 16195298 16224391)) (.spT (.lf 14902471 14902471) (.lf 16187394 16216487))) (.lf 21421829 21421829)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26651300 26651300) (.lf 29226453 29286894)) (.spT (.lf 26635567 26635567) (.lf 29212189 29272630))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14898121 14898121) (.lf 16187402 16216508)) (.spT (.lf 14893798 14893798) (.lf 16179502 16208607))) (.lf 21409325 21409325)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14889500 14889500) (.lf 16179498 16208607)) (.spT (.lf 14885228 14885228) (.lf 16171602 16200711))) (.lf 21396971 21396971)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26620020 26620020) (.lf 29197939 29258367)) (.spT (.lf 26604660 26604660) (.lf 29169439 29229867))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14880983 14880983) (.lf 16163702 16192847)) (.spT (.lf 14876763 14876763) (.lf 16163702 16192847))) (.lf 21384767 21384767)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14872569 14872569) (.lf 16155809 16183684)) (.spT (.lf 14868400 14868400) (.lf 16155809 16183684))) (.lf 21372711 21372711)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26589485 26589485) (.lf 29155189 29215626)) (.spT (.lf 26574495 26574495) (.lf 29140953 29201390))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14864258 14864258) (.lf 16147928 16175830)) (.spT (.lf 14860141 14860141) (.lf 16147928 16175830))) (.lf 21360803 21360803)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14856050 14856050) (.lf 16140043 16169217)) (.spT (.lf 14851984 14851984) (.lf 16132166 16161340))) (.lf 21349043 21349043)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_216_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26559689 26559689) (.lf 29126738 29187154)) (.spT (.lf 26545066 26545066) (.lf 29112523 29172939))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_216 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14915677 14915677) (.lf 16203210 16232299)) (.spT (.lf 14911249 14911249) (.lf 16203210 16232299))) (.lf 21434482 21434482)) (.spT (.spC (.spT (.lf 14906847 14906847) (.lf 16195298 16224391)) (.spT (.lf 14902471 14902471) (.lf 16187394 16216487))) (.lf 21421829 21421829))) (.spC (.spT (.lf 26651300 26651300) (.lf 29226453 29286894)) (.spT (.lf 26635567 26635567) (.lf 29212189 29272630)))) (.spT (.spC (.spT (.spC (.spT (.lf 14898121 14898121) (.lf 16187402 16216508)) (.spT (.lf 14893798 14893798) (.lf 16179502 16208607))) (.lf 21409325 21409325)) (.spT (.spC (.spT (.lf 14889500 14889500) (.lf 16179498 16208607)) (.spT (.lf 14885228 14885228) (.lf 16171602 16200711))) (.lf 21396971 21396971))) (.spC (.spT (.lf 26620020 26620020) (.lf 29197939 29258367)) (.spT (.lf 26604660 26604660) (.lf 29169439 29229867))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14880983 14880983) (.lf 16163702 16192847)) (.spT (.lf 14876763 14876763) (.lf 16163702 16192847))) (.lf 21384767 21384767)) (.spT (.spC (.spT (.lf 14872569 14872569) (.lf 16155809 16183684)) (.spT (.lf 14868400 14868400) (.lf 16155809 16183684))) (.lf 21372711 21372711))) (.spC (.spT (.lf 26589485 26589485) (.lf 29155189 29215626)) (.spT (.lf 26574495 26574495) (.lf 29140953 29201390)))) (.spT (.spC (.spT (.spC (.spT (.lf 14864258 14864258) (.lf 16147928 16175830)) (.spT (.lf 14860141 14860141) (.lf 16147928 16175830))) (.lf 21360803 21360803)) (.spT (.spC (.spT (.lf 14856050 14856050) (.lf 16140043 16169217)) (.spT (.lf 14851984 14851984) (.lf 16132166 16161340))) (.lf 21349043 21349043))) (.spC (.spT (.lf 26559689 26559689) (.lf 29126738 29187154)) (.spT (.lf 26545066 26545066) (.lf 29112523 29172939)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239930228376230667878592937984, 0, true⟩) (by decide +kernel) c4_B0a_sub_216_p0 c4_B0a_sub_216_p1) c4_B0a_sub_216_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240084970881141340412955328512, 0, true⟩) (by decide +kernel) c4_B0a_sub_216_p3 c4_B0a_sub_216_p4) c4_B0a_sub_216_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240239713386052012947317719040, 0, true⟩) (by decide +kernel) c4_B0a_sub_216_p6 c4_B0a_sub_216_p7) c4_B0a_sub_216_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240394455890962685481680109568, 0, true⟩) (by decide +kernel) c4_B0a_sub_216_p9 c4_B0a_sub_216_p10) c4_B0a_sub_216_p11)))

private theorem c4_B0a_sub_217_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14847944 14847944) (.lf 16132159 16161328)) (.spT (.lf 14843929 14843929) (.lf 16124286 16153455))) (.lf 21337429 21337429)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14839940 14839940) (.lf 16124286 16152188)) (.spT (.lf 14835976 14835976) (.lf 16116412 16144314))) (.lf 21325962 21325962)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26530626 26530626) (.lf 29098294 29158679)) (.spT (.lf 26516368 26516368) (.lf 29084093 29144478))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14832038 14832038) (.lf 16116412 16145599)) (.spT (.lf 14828125 14828125) (.lf 16108547 16137733))) (.lf 21314641 21314641)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14824237 14824237) (.lf 16108547 16136467)) (.spT (.lf 14820374 14820374) (.lf 16100681 16128601))) (.lf 21303466 21303466)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26502292 26502292) (.lf 29069892 29116075)) (.spT (.lf 26488396 26488396) (.lf 29055704 29101888))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14816537 14816537) (.lf 16100677 16128604)) (.spT (.lf 14812725 14812725) (.lf 16092820 16120746))) (.lf 21292435 21292435)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14808937 14808937) (.lf 16092816 16112888)) (.spT (.lf 14805175 14805175) (.lf 16084962 16112888))) (.lf 21281548 21281548)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26474680 26474680) (.lf 29041510 29087682)) (.spT (.lf 26461145 26461145) (.lf 29027337 29073509))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14801438 14801438) (.lf 16084954 16111628)) (.spT (.lf 14797726 14797726) (.lf 16077104 16103778))) (.lf 21270806 21270806)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14794039 14794039) (.lf 16077100 16103778)) (.spT (.lf 14790376 14790376) (.lf 16069254 16095932))) (.lf 21260207 21260207)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_217_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26447788 26447788) (.lf 29013149 29061833)) (.spT (.lf 26434609 26434609) (.lf 28998990 29047673))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_217 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14847944 14847944) (.lf 16132159 16161328)) (.spT (.lf 14843929 14843929) (.lf 16124286 16153455))) (.lf 21337429 21337429)) (.spT (.spC (.spT (.lf 14839940 14839940) (.lf 16124286 16152188)) (.spT (.lf 14835976 14835976) (.lf 16116412 16144314))) (.lf 21325962 21325962))) (.spC (.spT (.lf 26530626 26530626) (.lf 29098294 29158679)) (.spT (.lf 26516368 26516368) (.lf 29084093 29144478)))) (.spT (.spC (.spT (.spC (.spT (.lf 14832038 14832038) (.lf 16116412 16145599)) (.spT (.lf 14828125 14828125) (.lf 16108547 16137733))) (.lf 21314641 21314641)) (.spT (.spC (.spT (.lf 14824237 14824237) (.lf 16108547 16136467)) (.spT (.lf 14820374 14820374) (.lf 16100681 16128601))) (.lf 21303466 21303466))) (.spC (.spT (.lf 26502292 26502292) (.lf 29069892 29116075)) (.spT (.lf 26488396 26488396) (.lf 29055704 29101888))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14816537 14816537) (.lf 16100677 16128604)) (.spT (.lf 14812725 14812725) (.lf 16092820 16120746))) (.lf 21292435 21292435)) (.spT (.spC (.spT (.lf 14808937 14808937) (.lf 16092816 16112888)) (.spT (.lf 14805175 14805175) (.lf 16084962 16112888))) (.lf 21281548 21281548))) (.spC (.spT (.lf 26474680 26474680) (.lf 29041510 29087682)) (.spT (.lf 26461145 26461145) (.lf 29027337 29073509)))) (.spT (.spC (.spT (.spC (.spT (.lf 14801438 14801438) (.lf 16084954 16111628)) (.spT (.lf 14797726 14797726) (.lf 16077104 16103778))) (.lf 21270806 21270806)) (.spT (.spC (.spT (.lf 14794039 14794039) (.lf 16077100 16103778)) (.spT (.lf 14790376 14790376) (.lf 16069254 16095932))) (.lf 21260207 21260207))) (.spC (.spT (.lf 26447788 26447788) (.lf 29013149 29061833)) (.spT (.lf 26434609 26434609) (.lf 28998990 29047673)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240549198395873358016042500096, 0, true⟩) (by decide +kernel) c4_B0a_sub_217_p0 c4_B0a_sub_217_p1) c4_B0a_sub_217_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240703940900784030550404890624, 0, true⟩) (by decide +kernel) c4_B0a_sub_217_p3 c4_B0a_sub_217_p4) c4_B0a_sub_217_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240858683405694703084767281152, 0, true⟩) (by decide +kernel) c4_B0a_sub_217_p6 c4_B0a_sub_217_p7) c4_B0a_sub_217_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241013425910605375619129671680, 0, true⟩) (by decide +kernel) c4_B0a_sub_217_p9 c4_B0a_sub_217_p10) c4_B0a_sub_217_p11)))

private theorem c4_B0a_sub_218_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14786739 14786739) (.lf 16069395 16094814)) (.spT (.lf 14783126 14783126) (.lf 16061552 16086971))) (.lf 21249751 21249751)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14779538 14779538) (.lf 16061549 16086967)) (.spT (.lf 14775975 14775975) (.lf 16053710 16079129))) (.lf 21239437 21239437)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26421608 26421608) (.lf 28985084 29033754)) (.spT (.lf 26408784 26408784) (.lf 28970938 29019608))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14772436 14772436) (.lf 16053710 16079138)) (.spT (.lf 14768922 14768922) (.lf 16045875 16071303))) (.lf 21229265 21229265)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14765433 14765433) (.lf 16045871 16071299)) (.spT (.lf 14761968 14761968) (.lf 16038040 16063468))) (.lf 21219235 21219235)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26396137 26396137) (.lf 28956793 29005449)) (.spT (.lf 26383665 26383665) (.lf 28942660 28991317))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14758528 14758528) (.lf 16038040 16063477)) (.spT (.lf 14755112 14755112) (.lf 16030213 16055649))) (.lf 21209346 21209346)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14751721 14751721) (.lf 16030209 16055646)) (.spT (.lf 14748354 14748354) (.lf 16022386 16047822))) (.lf 21199598 21199598)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26371369 26371369) (.lf 28928528 28977171)) (.spT (.lf 26359248 26359248) (.lf 28914410 28963052))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14745011 14745011) (.lf 16022386 16047831)) (.spT (.lf 14741693 14741693) (.lf 16022386 16040008))) (.lf 21189990 21189990)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14738399 14738399) (.lf 16014566 16040011)) (.spT (.lf 14735130 14735130) (.lf 16014566 16032192))) (.lf 21180521 21180521)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_218_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26347302 26347302) (.lf 28900291 28948920)) (.spT (.lf 26335529 26335529) (.lf 28886187 28934815))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_218 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14786739 14786739) (.lf 16069395 16094814)) (.spT (.lf 14783126 14783126) (.lf 16061552 16086971))) (.lf 21249751 21249751)) (.spT (.spC (.spT (.lf 14779538 14779538) (.lf 16061549 16086967)) (.spT (.lf 14775975 14775975) (.lf 16053710 16079129))) (.lf 21239437 21239437))) (.spC (.spT (.lf 26421608 26421608) (.lf 28985084 29033754)) (.spT (.lf 26408784 26408784) (.lf 28970938 29019608)))) (.spT (.spC (.spT (.spC (.spT (.lf 14772436 14772436) (.lf 16053710 16079138)) (.spT (.lf 14768922 14768922) (.lf 16045875 16071303))) (.lf 21229265 21229265)) (.spT (.spC (.spT (.lf 14765433 14765433) (.lf 16045871 16071299)) (.spT (.lf 14761968 14761968) (.lf 16038040 16063468))) (.lf 21219235 21219235))) (.spC (.spT (.lf 26396137 26396137) (.lf 28956793 29005449)) (.spT (.lf 26383665 26383665) (.lf 28942660 28991317))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14758528 14758528) (.lf 16038040 16063477)) (.spT (.lf 14755112 14755112) (.lf 16030213 16055649))) (.lf 21209346 21209346)) (.spT (.spC (.spT (.lf 14751721 14751721) (.lf 16030209 16055646)) (.spT (.lf 14748354 14748354) (.lf 16022386 16047822))) (.lf 21199598 21199598))) (.spC (.spT (.lf 26371369 26371369) (.lf 28928528 28977171)) (.spT (.lf 26359248 26359248) (.lf 28914410 28963052)))) (.spT (.spC (.spT (.spC (.spT (.lf 14745011 14745011) (.lf 16022386 16047831)) (.spT (.lf 14741693 14741693) (.lf 16022386 16040008))) (.lf 21189990 21189990)) (.spT (.spC (.spT (.lf 14738399 14738399) (.lf 16014566 16040011)) (.spT (.lf 14735130 14735130) (.lf 16014566 16032192))) (.lf 21180521 21180521))) (.spC (.spT (.lf 26347302 26347302) (.lf 28900291 28948920)) (.spT (.lf 26335529 26335529) (.lf 28886187 28934815)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩) (by decide +kernel) c4_B0a_sub_218_p0 c4_B0a_sub_218_p1) c4_B0a_sub_218_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩) (by decide +kernel) c4_B0a_sub_218_p3 c4_B0a_sub_218_p4) c4_B0a_sub_218_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩) (by decide +kernel) c4_B0a_sub_218_p6 c4_B0a_sub_218_p7) c4_B0a_sub_218_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩) (by decide +kernel) c4_B0a_sub_218_p9 c4_B0a_sub_218_p10) c4_B0a_sub_218_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15071554 15071554) (.lf 16370018 16409242)) (.spT (.lf 15066257 15066257) (.lf 16362024 16401249))) (.lf 21657892 21657892)) (.spT (.spC (.spT (.lf 15060988 15060988) (.lf 16362024 16393263)) (.spT (.lf 15055748 15055748) (.lf 16354039 16385278))) (.lf 21642748 21642748))) (.spC (.spT (.lf 26929085 26929085) (.lf 29527331 29599517)) (.spT (.lf 26910254 26910254) (.lf 29498510 29570696)))) (.spT (.spC (.spT (.spC (.spT (.lf 15050535 15050535) (.lf 16346061 16385313)) (.spT (.lf 15045350 15045350) (.lf 16346061 16377331))) (.lf 21627764 21627764)) (.spT (.spC (.spT (.lf 15040193 15040193) (.lf 16338080 16369358)) (.spT (.lf 15035064 15035064) (.lf 16330106 16361384))) (.lf 21612940 21612940))) (.spC (.spT (.lf 26891623 26891623) (.lf 29484120 29556285)) (.spT (.lf 26873191 26873191) (.lf 29469731 29541895))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15029962 15029962) (.lf 16330095 16361403)) (.spT (.lf 15024889 15024889) (.lf 16322125 16353433))) (.lf 21598275 21598275)) (.spT (.spC (.spT (.lf 15019842 15019842) (.lf 16314159 16345471)) (.spT (.lf 15014823 15014823) (.lf 16314159 16345471))) (.lf 21583769 21583769))) (.spC (.spT (.lf 26854958 26854958) (.lf 29440944 29513088)) (.spT (.lf 26836921 26836921) (.lf 29426576 29498720)))) (.spT (.spC (.spT (.spC (.spT (.lf 15009832 15009832) (.lf 16306193 16337531)) (.spT (.lf 15004868 15004868) (.lf 16298235 16329573))) (.lf 21569421 21569421)) (.spT (.spC (.spT (.lf 14999931 14999931) (.lf 16298231 16329573)) (.spT (.lf 14995022 14995022) (.lf 16290277 16321619))) (.lf 21555231 21555231))) (.spC (.spT (.lf 26819081 26819081) (.lf 29412208 29484337)) (.spT (.lf 26801437 26801437) (.lf 29383499 29455628)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14990139 14990139) (.lf 16282373 16313704)) (.spT (.lf 14985284 14985284) (.lf 16282373 16313704))) (.lf 21541197 21541197)) (.spT (.spC (.spT (.lf 14980456 14980456) (.lf 16274426 16304478)) (.spT (.lf 14975655 14975655) (.lf 16266480 16296531))) (.lf 21527318 21527318))) (.spC (.spT (.lf 26783987 26783987) (.lf 29369242 29441305)) (.spT (.lf 26766731 26766731) (.lf 29354909 29426971)))) (.spT (.spC (.spT (.spC (.spT (.lf 14970881 14970881) (.lf 16266480 16295280)) (.spT (.lf 14966134 14966134) (.lf 16258541 16287341))) (.lf 21513595 21513595)) (.spT (.spC (.spT (.lf 14961414 14961414) (.lf 16250602 16287341)) (.spT (.lf 14956721 14956721) (.lf 16250602 16279406))) (.lf 21500027 21500027))) (.spC (.spT (.lf 26749668 26749668) (.lf 29326256 29400850)) (.spT (.lf 26732797 26732797) (.lf 29311936 29386531))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14952054 14952054) (.lf 16242660 16271496)) (.spT (.lf 14947414 14947414) (.lf 16242660 16271496))) (.lf 21486613 21486613)) (.spT (.spC (.spT (.lf 14942801 14942801) (.lf 16234729 16263569)) (.spT (.lf 14938214 14938214) (.lf 16226805 16255646))) (.lf 21473352 21473352))) (.spC (.spT (.lf 26716118 26716118) (.lf 29297610 29357875)) (.spT (.lf 26699630 26699630) (.lf 29283311 29343577)))) (.spT (.spC (.spT (.spC (.spT (.lf 14933654 14933654) (.lf 16226805 16255659)) (.spT (.lf 14929120 14929120) (.lf 16218886 16247739))) (.lf 21460243 21460243)) (.spT (.spC (.spT (.lf 14924613 14924613) (.lf 16210967 16239824)) (.spT (.lf 14920132 14920132) (.lf 16210967 16239824))) (.lf 21447287 21447287))) (.spC (.spT (.lf 26683331 26683331) (.lf 29254728 29329264)) (.spT (.lf 26667221 26667221) (.lf 29240444 29300695)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14915677 14915677) (.lf 16203210 16232299)) (.spT (.lf 14911249 14911249) (.lf 16203210 16232299))) (.lf 21434482 21434482)) (.spT (.spC (.spT (.lf 14906847 14906847) (.lf 16195298 16224391)) (.spT (.lf 14902471 14902471) (.lf 16187394 16216487))) (.lf 21421829 21421829))) (.spC (.spT (.lf 26651300 26651300) (.lf 29226453 29286894)) (.spT (.lf 26635567 26635567) (.lf 29212189 29272630)))) (.spT (.spC (.spT (.spC (.spT (.lf 14898121 14898121) (.lf 16187402 16216508)) (.spT (.lf 14893798 14893798) (.lf 16179502 16208607))) (.lf 21409325 21409325)) (.spT (.spC (.spT (.lf 14889500 14889500) (.lf 16179498 16208607)) (.spT (.lf 14885228 14885228) (.lf 16171602 16200711))) (.lf 21396971 21396971))) (.spC (.spT (.lf 26620020 26620020) (.lf 29197939 29258367)) (.spT (.lf 26604660 26604660) (.lf 29169439 29229867))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14880983 14880983) (.lf 16163702 16192847)) (.spT (.lf 14876763 14876763) (.lf 16163702 16192847))) (.lf 21384767 21384767)) (.spT (.spC (.spT (.lf 14872569 14872569) (.lf 16155809 16183684)) (.spT (.lf 14868400 14868400) (.lf 16155809 16183684))) (.lf 21372711 21372711))) (.spC (.spT (.lf 26589485 26589485) (.lf 29155189 29215626)) (.spT (.lf 26574495 26574495) (.lf 29140953 29201390)))) (.spT (.spC (.spT (.spC (.spT (.lf 14864258 14864258) (.lf 16147928 16175830)) (.spT (.lf 14860141 14860141) (.lf 16147928 16175830))) (.lf 21360803 21360803)) (.spT (.spC (.spT (.lf 14856050 14856050) (.lf 16140043 16169217)) (.spT (.lf 14851984 14851984) (.lf 16132166 16161340))) (.lf 21349043 21349043))) (.spC (.spT (.lf 26559689 26559689) (.lf 29126738 29187154)) (.spT (.lf 26545066 26545066) (.lf 29112523 29172939)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14847944 14847944) (.lf 16132159 16161328)) (.spT (.lf 14843929 14843929) (.lf 16124286 16153455))) (.lf 21337429 21337429)) (.spT (.spC (.spT (.lf 14839940 14839940) (.lf 16124286 16152188)) (.spT (.lf 14835976 14835976) (.lf 16116412 16144314))) (.lf 21325962 21325962))) (.spC (.spT (.lf 26530626 26530626) (.lf 29098294 29158679)) (.spT (.lf 26516368 26516368) (.lf 29084093 29144478)))) (.spT (.spC (.spT (.spC (.spT (.lf 14832038 14832038) (.lf 16116412 16145599)) (.spT (.lf 14828125 14828125) (.lf 16108547 16137733))) (.lf 21314641 21314641)) (.spT (.spC (.spT (.lf 14824237 14824237) (.lf 16108547 16136467)) (.spT (.lf 14820374 14820374) (.lf 16100681 16128601))) (.lf 21303466 21303466))) (.spC (.spT (.lf 26502292 26502292) (.lf 29069892 29116075)) (.spT (.lf 26488396 26488396) (.lf 29055704 29101888))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14816537 14816537) (.lf 16100677 16128604)) (.spT (.lf 14812725 14812725) (.lf 16092820 16120746))) (.lf 21292435 21292435)) (.spT (.spC (.spT (.lf 14808937 14808937) (.lf 16092816 16112888)) (.spT (.lf 14805175 14805175) (.lf 16084962 16112888))) (.lf 21281548 21281548))) (.spC (.spT (.lf 26474680 26474680) (.lf 29041510 29087682)) (.spT (.lf 26461145 26461145) (.lf 29027337 29073509)))) (.spT (.spC (.spT (.spC (.spT (.lf 14801438 14801438) (.lf 16084954 16111628)) (.spT (.lf 14797726 14797726) (.lf 16077104 16103778))) (.lf 21270806 21270806)) (.spT (.spC (.spT (.lf 14794039 14794039) (.lf 16077100 16103778)) (.spT (.lf 14790376 14790376) (.lf 16069254 16095932))) (.lf 21260207 21260207))) (.spC (.spT (.lf 26447788 26447788) (.lf 29013149 29061833)) (.spT (.lf 26434609 26434609) (.lf 28998990 29047673)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14786739 14786739) (.lf 16069395 16094814)) (.spT (.lf 14783126 14783126) (.lf 16061552 16086971))) (.lf 21249751 21249751)) (.spT (.spC (.spT (.lf 14779538 14779538) (.lf 16061549 16086967)) (.spT (.lf 14775975 14775975) (.lf 16053710 16079129))) (.lf 21239437 21239437))) (.spC (.spT (.lf 26421608 26421608) (.lf 28985084 29033754)) (.spT (.lf 26408784 26408784) (.lf 28970938 29019608)))) (.spT (.spC (.spT (.spC (.spT (.lf 14772436 14772436) (.lf 16053710 16079138)) (.spT (.lf 14768922 14768922) (.lf 16045875 16071303))) (.lf 21229265 21229265)) (.spT (.spC (.spT (.lf 14765433 14765433) (.lf 16045871 16071299)) (.spT (.lf 14761968 14761968) (.lf 16038040 16063468))) (.lf 21219235 21219235))) (.spC (.spT (.lf 26396137 26396137) (.lf 28956793 29005449)) (.spT (.lf 26383665 26383665) (.lf 28942660 28991317))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14758528 14758528) (.lf 16038040 16063477)) (.spT (.lf 14755112 14755112) (.lf 16030213 16055649))) (.lf 21209346 21209346)) (.spT (.spC (.spT (.lf 14751721 14751721) (.lf 16030209 16055646)) (.spT (.lf 14748354 14748354) (.lf 16022386 16047822))) (.lf 21199598 21199598))) (.spC (.spT (.lf 26371369 26371369) (.lf 28928528 28977171)) (.spT (.lf 26359248 26359248) (.lf 28914410 28963052)))) (.spT (.spC (.spT (.spC (.spT (.lf 14745011 14745011) (.lf 16022386 16047831)) (.spT (.lf 14741693 14741693) (.lf 16022386 16040008))) (.lf 21189990 21189990)) (.spT (.spC (.spT (.lf 14738399 14738399) (.lf 16014566 16040011)) (.spT (.lf 14735130 14735130) (.lf 16014566 16032192))) (.lf 21180521 21180521))) (.spC (.spT (.lf 26347302 26347302) (.lf 28900291 28948920)) (.spT (.lf 26335529 26335529) (.lf 28886187 28934815)))))) = true) :=
  ⟨c4_B0a_sub_214, c4_B0a_sub_215, c4_B0a_sub_216, c4_B0a_sub_217, c4_B0a_sub_218⟩
