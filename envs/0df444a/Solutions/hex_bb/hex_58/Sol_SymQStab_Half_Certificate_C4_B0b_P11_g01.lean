-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P11_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:08.370579+00:00
-- url     : https://prove2.me/submissions/5288dc80-d68a-46d3-85e4-2ce7e466c990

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

private theorem c4_B0b_sub_173_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14554400 14554400) (.lf 15859272 16003471)) (.spT (.lf 14544215 14544215) (.lf 15859272 15995735))) (.lf 21463069 21463069)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14534078 14534078) (.lf 15843799 15980262)) (.spT (.lf 14523987 14523987) (.lf 15836063 15972526))) (.lf 21450962 21450962)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26994084 26994084) (.lf 29606839 29889335)) (.spT (.lf 26988511 26988511) (.lf 29621274 29889335))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14513944 14513944) (.lf 15820598 15960928)) (.spT (.lf 14503948 14503948) (.lf 15820598 15953196))) (.lf 21439074 21439074)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14493998 14493998) (.lf 15812790 15948175)) (.spT (.lf 14484094 14484094) (.lf 15805073 15940458))) (.lf 21427403 21427403)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26983182 26983182) (.lf 29606810 29889279)) (.spT (.lf 26978094 26978094) (.lf 29606810 29889279))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14474236 14474236) (.lf 15794625 15924812)) (.spT (.lf 14464425 14464425) (.lf 15786913 15917099))) (.lf 21415947 21415947)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14454659 14454659) (.lf 15779201 15911722)) (.spT (.lf 14444938 14444938) (.lf 15763777 15896298))) (.lf 21404705 21404705)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26973245 26973245) (.lf 29592368 29878104)) (.spT (.lf 26968635 26968635) (.lf 29592368 29878104))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14435263 14435263) (.lf 15756113 15894162)) (.spT (.lf 14425633 14425633) (.lf 15756113 15878760))) (.lf 21393675 21393675)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14416049 14416049) (.lf 15743018 15875125)) (.spT (.lf 14406508 14406508) (.lf 15735338 15867446))) (.lf 21382856 21382856)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_173_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26964261 26964261) (.lf 29614283 29877902)) (.spT (.lf 26960123 26960123) (.lf 29614283 29877902))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_173 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14554400 14554400) (.lf 15859272 16003471)) (.spT (.lf 14544215 14544215) (.lf 15859272 15995735))) (.lf 21463069 21463069)) (.spT (.spC (.spT (.lf 14534078 14534078) (.lf 15843799 15980262)) (.spT (.lf 14523987 14523987) (.lf 15836063 15972526))) (.lf 21450962 21450962))) (.spC (.spT (.lf 26994084 26994084) (.lf 29606839 29889335)) (.spT (.lf 26988511 26988511) (.lf 29621274 29889335)))) (.spT (.spC (.spT (.spC (.spT (.lf 14513944 14513944) (.lf 15820598 15960928)) (.spT (.lf 14503948 14503948) (.lf 15820598 15953196))) (.lf 21439074 21439074)) (.spT (.spC (.spT (.lf 14493998 14493998) (.lf 15812790 15948175)) (.spT (.lf 14484094 14484094) (.lf 15805073 15940458))) (.lf 21427403 21427403))) (.spC (.spT (.lf 26983182 26983182) (.lf 29606810 29889279)) (.spT (.lf 26978094 26978094) (.lf 29606810 29889279))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14474236 14474236) (.lf 15794625 15924812)) (.spT (.lf 14464425 14464425) (.lf 15786913 15917099))) (.lf 21415947 21415947)) (.spT (.spC (.spT (.lf 14454659 14454659) (.lf 15779201 15911722)) (.spT (.lf 14444938 14444938) (.lf 15763777 15896298))) (.lf 21404705 21404705))) (.spC (.spT (.lf 26973245 26973245) (.lf 29592368 29878104)) (.spT (.lf 26968635 26968635) (.lf 29592368 29878104)))) (.spT (.spC (.spT (.spC (.spT (.lf 14435263 14435263) (.lf 15756113 15894162)) (.spT (.lf 14425633 14425633) (.lf 15756113 15878760))) (.lf 21393675 21393675)) (.spT (.spC (.spT (.lf 14416049 14416049) (.lf 15743018 15875125)) (.spT (.lf 14406508 14406508) (.lf 15735338 15867446))) (.lf 21382856 21382856))) (.spC (.spT (.lf 26964261 26964261) (.lf 29614283 29877902)) (.spT (.lf 26960123 26960123) (.lf 29614283 29877902)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩) (by decide +kernel) c4_B0b_sub_173_p0 c4_B0b_sub_173_p1) c4_B0b_sub_173_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩) (by decide +kernel) c4_B0b_sub_173_p3 c4_B0b_sub_173_p4) c4_B0b_sub_173_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩) (by decide +kernel) c4_B0b_sub_173_p6 c4_B0b_sub_173_p7) c4_B0b_sub_173_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩) (by decide +kernel) c4_B0b_sub_173_p9 c4_B0b_sub_173_p10) c4_B0b_sub_173_p11)))

private theorem c4_B0b_sub_174_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14397013 14397013) (.lf 15729794 15854364)) (.spT (.lf 14387562 14387562) (.lf 15714477 15846706))) (.lf 21372246 21372246)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14378155 14378155) (.lf 15714433 15839032)) (.spT (.lf 14368792 14368792) (.lf 15699131 15831382))) (.lf 21361843 21361843)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26956217 26956217) (.lf 29599822 29877839)) (.spT (.lf 26952543 26952543) (.lf 29599822 29877839))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14359472 14359472) (.lf 15691466 15816109)) (.spT (.lf 14350197 14350197) (.lf 15683819 15808462))) (.lf 21351646 21351646)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14340965 14340965) (.lf 15676127 15800800)) (.spT (.lf 14331776 14331776) (.lf 15660848 15793160))) (.lf 21341654 21341654)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26949099 26949099) (.lf 29614247 29877793)) (.spT (.lf 26945884 26945884) (.lf 29614247 29877793))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14322630 14322630) (.lf 15653205 15785551)) (.spT (.lf 14313528 14313528) (.lf 15653205 15777915))) (.lf 21331864 21331864)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14304468 14304468) (.lf 15637889 15770257)) (.spT (.lf 14295450 14295450) (.lf 15637889 15762629))) (.lf 21322276 21322276)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26942897 26942897) (.lf 29603414 29877764)) (.spT (.lf 26940135 26940135) (.lf 29617868 29877764))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14286476 14286476) (.lf 15627082 15745447)) (.spT (.lf 14277543 14277543) (.lf 15619459 15745447))) (.lf 21312889 21312889)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14268652 14268652) (.lf 15611843 15737845)) (.spT (.lf 14259803 14259803) (.lf 15604224 15730226))) (.lf 21303700 21303700)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_174_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26937597 26937597) (.lf 29617868 29880490)) (.spT (.lf 26935282 26935282) (.lf 29617868 29880490))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_174 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14397013 14397013) (.lf 15729794 15854364)) (.spT (.lf 14387562 14387562) (.lf 15714477 15846706))) (.lf 21372246 21372246)) (.spT (.spC (.spT (.lf 14378155 14378155) (.lf 15714433 15839032)) (.spT (.lf 14368792 14368792) (.lf 15699131 15831382))) (.lf 21361843 21361843))) (.spC (.spT (.lf 26956217 26956217) (.lf 29599822 29877839)) (.spT (.lf 26952543 26952543) (.lf 29599822 29877839)))) (.spT (.spC (.spT (.spC (.spT (.lf 14359472 14359472) (.lf 15691466 15816109)) (.spT (.lf 14350197 14350197) (.lf 15683819 15808462))) (.lf 21351646 21351646)) (.spT (.spC (.spT (.lf 14340965 14340965) (.lf 15676127 15800800)) (.spT (.lf 14331776 14331776) (.lf 15660848 15793160))) (.lf 21341654 21341654))) (.spC (.spT (.lf 26949099 26949099) (.lf 29614247 29877793)) (.spT (.lf 26945884 26945884) (.lf 29614247 29877793))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14322630 14322630) (.lf 15653205 15785551)) (.spT (.lf 14313528 14313528) (.lf 15653205 15777915))) (.lf 21331864 21331864)) (.spT (.spC (.spT (.lf 14304468 14304468) (.lf 15637889 15770257)) (.spT (.lf 14295450 14295450) (.lf 15637889 15762629))) (.lf 21322276 21322276))) (.spC (.spT (.lf 26942897 26942897) (.lf 29603414 29877764)) (.spT (.lf 26940135 26940135) (.lf 29617868 29877764)))) (.spT (.spC (.spT (.spC (.spT (.lf 14286476 14286476) (.lf 15627082 15745447)) (.spT (.lf 14277543 14277543) (.lf 15619459 15745447))) (.lf 21312889 21312889)) (.spT (.spC (.spT (.lf 14268652 14268652) (.lf 15611843 15737845)) (.spT (.lf 14259803 14259803) (.lf 15604224 15730226))) (.lf 21303700 21303700))) (.spC (.spT (.lf 26937597 26937597) (.lf 29617868 29880490)) (.spT (.lf 26935282 26935282) (.lf 29617868 29880490)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩) (by decide +kernel) c4_B0b_sub_174_p0 c4_B0b_sub_174_p1) c4_B0b_sub_174_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩) (by decide +kernel) c4_B0b_sub_174_p3 c4_B0b_sub_174_p4) c4_B0b_sub_174_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩) (by decide +kernel) c4_B0b_sub_174_p6 c4_B0b_sub_174_p7) c4_B0b_sub_174_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩) (by decide +kernel) c4_B0b_sub_174_p9 c4_B0b_sub_174_p10) c4_B0b_sub_174_p11)))

private theorem c4_B0b_sub_175_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14250996 14250996) (.lf 15596597 15721293)) (.spT (.lf 14242231 14242231) (.lf 15588982 15713677))) (.lf 21294709 21294709)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14233507 14233507) (.lf 15581381 15699856)) (.spT (.lf 14224824 14224824) (.lf 15573773 15692248))) (.lf 21285913 21285913)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26933189 26933189) (.lf 29606896 29869527)) (.spT (.lf 26931315 26931315) (.lf 29621366 29883998))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14216182 14216182) (.lf 15566172 15690926)) (.spT (.lf 14207581 14207581) (.lf 15558568 15675717))) (.lf 21277312 21277312)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14199021 14199021) (.lf 15550971 15668134)) (.spT (.lf 14190502 14190502) (.lf 15535770 15660533))) (.lf 21268905 21268905)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26929661 26929661) (.lf 29621373 29883975)) (.spT (.lf 26928224 26928224) (.lf 29621373 29883975))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14182022 14182022) (.lf 15537885 15655071)) (.spT (.lf 14173583 14173583) (.lf 15530306 15647492))) (.lf 21260690 21260690)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14165185 14165185) (.lf 15522719 15641292)) (.spT (.lf 14156826 14156826) (.lf 15515143 15633716))) (.lf 21252665 21252665)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26927003 26927003) (.lf 29621373 29883945)) (.spT (.lf 26925997 26925997) (.lf 29635830 29883945))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14148507 14148507) (.lf 15505823 15623070)) (.spT (.lf 14140227 14140227) (.lf 15498255 15615502))) (.lf 21244830 21244830)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14131987 14131987) (.lf 15490691 15607951)) (.spT (.lf 14123786 14123786) (.lf 15483127 15600387))) (.lf 21237184 21237184)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_175_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26925205 26925205) (.lf 29639284 29890167)) (.spT (.lf 26924625 26924625) (.lf 29639284 29890167))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_175 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14250996 14250996) (.lf 15596597 15721293)) (.spT (.lf 14242231 14242231) (.lf 15588982 15713677))) (.lf 21294709 21294709)) (.spT (.spC (.spT (.lf 14233507 14233507) (.lf 15581381 15699856)) (.spT (.lf 14224824 14224824) (.lf 15573773 15692248))) (.lf 21285913 21285913))) (.spC (.spT (.lf 26933189 26933189) (.lf 29606896 29869527)) (.spT (.lf 26931315 26931315) (.lf 29621366 29883998)))) (.spT (.spC (.spT (.spC (.spT (.lf 14216182 14216182) (.lf 15566172 15690926)) (.spT (.lf 14207581 14207581) (.lf 15558568 15675717))) (.lf 21277312 21277312)) (.spT (.spC (.spT (.lf 14199021 14199021) (.lf 15550971 15668134)) (.spT (.lf 14190502 14190502) (.lf 15535770 15660533))) (.lf 21268905 21268905))) (.spC (.spT (.lf 26929661 26929661) (.lf 29621373 29883975)) (.spT (.lf 26928224 26928224) (.lf 29621373 29883975))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14182022 14182022) (.lf 15537885 15655071)) (.spT (.lf 14173583 14173583) (.lf 15530306 15647492))) (.lf 21260690 21260690)) (.spT (.spC (.spT (.lf 14165185 14165185) (.lf 15522719 15641292)) (.spT (.lf 14156826 14156826) (.lf 15515143 15633716))) (.lf 21252665 21252665))) (.spC (.spT (.lf 26927003 26927003) (.lf 29621373 29883945)) (.spT (.lf 26925997 26925997) (.lf 29635830 29883945)))) (.spT (.spC (.spT (.spC (.spT (.lf 14148507 14148507) (.lf 15505823 15623070)) (.spT (.lf 14140227 14140227) (.lf 15498255 15615502))) (.lf 21244830 21244830)) (.spT (.spC (.spT (.lf 14131987 14131987) (.lf 15490691 15607951)) (.spT (.lf 14123786 14123786) (.lf 15483127 15600387))) (.lf 21237184 21237184))) (.spC (.spT (.lf 26925205 26925205) (.lf 29639284 29890167)) (.spT (.lf 26924625 26924625) (.lf 29639284 29890167)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩) (by decide +kernel) c4_B0b_sub_175_p0 c4_B0b_sub_175_p1) c4_B0b_sub_175_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩) (by decide +kernel) c4_B0b_sub_175_p3 c4_B0b_sub_175_p4) c4_B0b_sub_175_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩) (by decide +kernel) c4_B0b_sub_175_p6 c4_B0b_sub_175_p7) c4_B0b_sub_175_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩) (by decide +kernel) c4_B0b_sub_175_p9 c4_B0b_sub_175_p10) c4_B0b_sub_175_p11)))

private theorem c4_B0b_sub_176_p0 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14115625 14115625) (.lf 15478442 15596620)) (.spT (.lf 14107502 14107502) (.lf 15470888 15589066))) (.lf 21229724 21229724)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p1 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14099419 14099419) (.lf 15463371 15581566)) (.spT (.lf 14091374 14091374) (.lf 15455824 15574019))) (.lf 21222450 21222450)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p2 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26924256 26924256) (.lf 29639284 29890143)) (.spT (.lf 26924097 26924097) (.lf 29639284 29890143))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p3 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14083368 14083368) (.lf 15448277 15566507)) (.spT (.lf 14075400 14075400) (.lf 15440734 15558964))) (.lf 21215361 21215361)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p4 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14067470 14067470) (.lf 15433220 15550074)) (.spT (.lf 14059579 14059579) (.lf 15425684 15542538))) (.lf 21208456 21208456)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p5 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26924147 26924147) (.lf 29642636 29890151)) (.spT (.lf 26924404 26924404) (.lf 29642636 29890151))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p6 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14051725 14051725) (.lf 15422909 15538369)) (.spT (.lf 14043909 14043909) (.lf 15415382 15530842))) (.lf 21201732 21201732)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p7 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14036131 14036131) (.lf 15407862 15523342)) (.spT (.lf 14028391 14028391) (.lf 15400343 15515823))) (.lf 21195190 21195190)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p8 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26924868 26924868) (.lf 29657131 29904647)) (.spT (.lf 26925537 26925537) (.lf 29657131 29904647))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p9 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14020688 14020688) (.lf 15392823 15505254)) (.spT (.lf 14013022 14013022) (.lf 15385307 15497738))) (.lf 21188828 21188828)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p10 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14005394 14005394) (.lf 15385307 15497752)) (.spT (.lf 13997802 13997802) (.lf 15377794 15490240))) (.lf 21182645 21182645)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_176_p11 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26926410 26926410) (.lf 29671612 29911288)) (.spT (.lf 26927487 26927487) (.lf 29686093 29911288))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_176 :
    evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14115625 14115625) (.lf 15478442 15596620)) (.spT (.lf 14107502 14107502) (.lf 15470888 15589066))) (.lf 21229724 21229724)) (.spT (.spC (.spT (.lf 14099419 14099419) (.lf 15463371 15581566)) (.spT (.lf 14091374 14091374) (.lf 15455824 15574019))) (.lf 21222450 21222450))) (.spC (.spT (.lf 26924256 26924256) (.lf 29639284 29890143)) (.spT (.lf 26924097 26924097) (.lf 29639284 29890143)))) (.spT (.spC (.spT (.spC (.spT (.lf 14083368 14083368) (.lf 15448277 15566507)) (.spT (.lf 14075400 14075400) (.lf 15440734 15558964))) (.lf 21215361 21215361)) (.spT (.spC (.spT (.lf 14067470 14067470) (.lf 15433220 15550074)) (.spT (.lf 14059579 14059579) (.lf 15425684 15542538))) (.lf 21208456 21208456))) (.spC (.spT (.lf 26924147 26924147) (.lf 29642636 29890151)) (.spT (.lf 26924404 26924404) (.lf 29642636 29890151))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14051725 14051725) (.lf 15422909 15538369)) (.spT (.lf 14043909 14043909) (.lf 15415382 15530842))) (.lf 21201732 21201732)) (.spT (.spC (.spT (.lf 14036131 14036131) (.lf 15407862 15523342)) (.spT (.lf 14028391 14028391) (.lf 15400343 15515823))) (.lf 21195190 21195190))) (.spC (.spT (.lf 26924868 26924868) (.lf 29657131 29904647)) (.spT (.lf 26925537 26925537) (.lf 29657131 29904647)))) (.spT (.spC (.spT (.spC (.spT (.lf 14020688 14020688) (.lf 15392823 15505254)) (.spT (.lf 14013022 14013022) (.lf 15385307 15497738))) (.lf 21188828 21188828)) (.spT (.spC (.spT (.lf 14005394 14005394) (.lf 15385307 15497752)) (.spT (.lf 13997802 13997802) (.lf 15377794 15490240))) (.lf 21182645 21182645))) (.spC (.spT (.lf 26926410 26926410) (.lf 29671612 29911288)) (.spT (.lf 26927487 26927487) (.lf 29686093 29911288)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩) (by decide +kernel) c4_B0b_sub_176_p0 c4_B0b_sub_176_p1) c4_B0b_sub_176_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B0b_sub_176_p3 c4_B0b_sub_176_p4) c4_B0b_sub_176_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B0b_sub_176_p6 c4_B0b_sub_176_p7) c4_B0b_sub_176_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B0b_sub_176_p9 c4_B0b_sub_176_p10) c4_B0b_sub_176_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14554400 14554400) (.lf 15859272 16003471)) (.spT (.lf 14544215 14544215) (.lf 15859272 15995735))) (.lf 21463069 21463069)) (.spT (.spC (.spT (.lf 14534078 14534078) (.lf 15843799 15980262)) (.spT (.lf 14523987 14523987) (.lf 15836063 15972526))) (.lf 21450962 21450962))) (.spC (.spT (.lf 26994084 26994084) (.lf 29606839 29889335)) (.spT (.lf 26988511 26988511) (.lf 29621274 29889335)))) (.spT (.spC (.spT (.spC (.spT (.lf 14513944 14513944) (.lf 15820598 15960928)) (.spT (.lf 14503948 14503948) (.lf 15820598 15953196))) (.lf 21439074 21439074)) (.spT (.spC (.spT (.lf 14493998 14493998) (.lf 15812790 15948175)) (.spT (.lf 14484094 14484094) (.lf 15805073 15940458))) (.lf 21427403 21427403))) (.spC (.spT (.lf 26983182 26983182) (.lf 29606810 29889279)) (.spT (.lf 26978094 26978094) (.lf 29606810 29889279))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14474236 14474236) (.lf 15794625 15924812)) (.spT (.lf 14464425 14464425) (.lf 15786913 15917099))) (.lf 21415947 21415947)) (.spT (.spC (.spT (.lf 14454659 14454659) (.lf 15779201 15911722)) (.spT (.lf 14444938 14444938) (.lf 15763777 15896298))) (.lf 21404705 21404705))) (.spC (.spT (.lf 26973245 26973245) (.lf 29592368 29878104)) (.spT (.lf 26968635 26968635) (.lf 29592368 29878104)))) (.spT (.spC (.spT (.spC (.spT (.lf 14435263 14435263) (.lf 15756113 15894162)) (.spT (.lf 14425633 14425633) (.lf 15756113 15878760))) (.lf 21393675 21393675)) (.spT (.spC (.spT (.lf 14416049 14416049) (.lf 15743018 15875125)) (.spT (.lf 14406508 14406508) (.lf 15735338 15867446))) (.lf 21382856 21382856))) (.spC (.spT (.lf 26964261 26964261) (.lf 29614283 29877902)) (.spT (.lf 26960123 26960123) (.lf 29614283 29877902)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14397013 14397013) (.lf 15729794 15854364)) (.spT (.lf 14387562 14387562) (.lf 15714477 15846706))) (.lf 21372246 21372246)) (.spT (.spC (.spT (.lf 14378155 14378155) (.lf 15714433 15839032)) (.spT (.lf 14368792 14368792) (.lf 15699131 15831382))) (.lf 21361843 21361843))) (.spC (.spT (.lf 26956217 26956217) (.lf 29599822 29877839)) (.spT (.lf 26952543 26952543) (.lf 29599822 29877839)))) (.spT (.spC (.spT (.spC (.spT (.lf 14359472 14359472) (.lf 15691466 15816109)) (.spT (.lf 14350197 14350197) (.lf 15683819 15808462))) (.lf 21351646 21351646)) (.spT (.spC (.spT (.lf 14340965 14340965) (.lf 15676127 15800800)) (.spT (.lf 14331776 14331776) (.lf 15660848 15793160))) (.lf 21341654 21341654))) (.spC (.spT (.lf 26949099 26949099) (.lf 29614247 29877793)) (.spT (.lf 26945884 26945884) (.lf 29614247 29877793))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14322630 14322630) (.lf 15653205 15785551)) (.spT (.lf 14313528 14313528) (.lf 15653205 15777915))) (.lf 21331864 21331864)) (.spT (.spC (.spT (.lf 14304468 14304468) (.lf 15637889 15770257)) (.spT (.lf 14295450 14295450) (.lf 15637889 15762629))) (.lf 21322276 21322276))) (.spC (.spT (.lf 26942897 26942897) (.lf 29603414 29877764)) (.spT (.lf 26940135 26940135) (.lf 29617868 29877764)))) (.spT (.spC (.spT (.spC (.spT (.lf 14286476 14286476) (.lf 15627082 15745447)) (.spT (.lf 14277543 14277543) (.lf 15619459 15745447))) (.lf 21312889 21312889)) (.spT (.spC (.spT (.lf 14268652 14268652) (.lf 15611843 15737845)) (.spT (.lf 14259803 14259803) (.lf 15604224 15730226))) (.lf 21303700 21303700))) (.spC (.spT (.lf 26937597 26937597) (.lf 29617868 29880490)) (.spT (.lf 26935282 26935282) (.lf 29617868 29880490)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14250996 14250996) (.lf 15596597 15721293)) (.spT (.lf 14242231 14242231) (.lf 15588982 15713677))) (.lf 21294709 21294709)) (.spT (.spC (.spT (.lf 14233507 14233507) (.lf 15581381 15699856)) (.spT (.lf 14224824 14224824) (.lf 15573773 15692248))) (.lf 21285913 21285913))) (.spC (.spT (.lf 26933189 26933189) (.lf 29606896 29869527)) (.spT (.lf 26931315 26931315) (.lf 29621366 29883998)))) (.spT (.spC (.spT (.spC (.spT (.lf 14216182 14216182) (.lf 15566172 15690926)) (.spT (.lf 14207581 14207581) (.lf 15558568 15675717))) (.lf 21277312 21277312)) (.spT (.spC (.spT (.lf 14199021 14199021) (.lf 15550971 15668134)) (.spT (.lf 14190502 14190502) (.lf 15535770 15660533))) (.lf 21268905 21268905))) (.spC (.spT (.lf 26929661 26929661) (.lf 29621373 29883975)) (.spT (.lf 26928224 26928224) (.lf 29621373 29883975))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14182022 14182022) (.lf 15537885 15655071)) (.spT (.lf 14173583 14173583) (.lf 15530306 15647492))) (.lf 21260690 21260690)) (.spT (.spC (.spT (.lf 14165185 14165185) (.lf 15522719 15641292)) (.spT (.lf 14156826 14156826) (.lf 15515143 15633716))) (.lf 21252665 21252665))) (.spC (.spT (.lf 26927003 26927003) (.lf 29621373 29883945)) (.spT (.lf 26925997 26925997) (.lf 29635830 29883945)))) (.spT (.spC (.spT (.spC (.spT (.lf 14148507 14148507) (.lf 15505823 15623070)) (.spT (.lf 14140227 14140227) (.lf 15498255 15615502))) (.lf 21244830 21244830)) (.spT (.spC (.spT (.lf 14131987 14131987) (.lf 15490691 15607951)) (.spT (.lf 14123786 14123786) (.lf 15483127 15600387))) (.lf 21237184 21237184))) (.spC (.spT (.lf 26925205 26925205) (.lf 29639284 29890167)) (.spT (.lf 26924625 26924625) (.lf 29639284 29890167)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14115625 14115625) (.lf 15478442 15596620)) (.spT (.lf 14107502 14107502) (.lf 15470888 15589066))) (.lf 21229724 21229724)) (.spT (.spC (.spT (.lf 14099419 14099419) (.lf 15463371 15581566)) (.spT (.lf 14091374 14091374) (.lf 15455824 15574019))) (.lf 21222450 21222450))) (.spC (.spT (.lf 26924256 26924256) (.lf 29639284 29890143)) (.spT (.lf 26924097 26924097) (.lf 29639284 29890143)))) (.spT (.spC (.spT (.spC (.spT (.lf 14083368 14083368) (.lf 15448277 15566507)) (.spT (.lf 14075400 14075400) (.lf 15440734 15558964))) (.lf 21215361 21215361)) (.spT (.spC (.spT (.lf 14067470 14067470) (.lf 15433220 15550074)) (.spT (.lf 14059579 14059579) (.lf 15425684 15542538))) (.lf 21208456 21208456))) (.spC (.spT (.lf 26924147 26924147) (.lf 29642636 29890151)) (.spT (.lf 26924404 26924404) (.lf 29642636 29890151))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14051725 14051725) (.lf 15422909 15538369)) (.spT (.lf 14043909 14043909) (.lf 15415382 15530842))) (.lf 21201732 21201732)) (.spT (.spC (.spT (.lf 14036131 14036131) (.lf 15407862 15523342)) (.spT (.lf 14028391 14028391) (.lf 15400343 15515823))) (.lf 21195190 21195190))) (.spC (.spT (.lf 26924868 26924868) (.lf 29657131 29904647)) (.spT (.lf 26925537 26925537) (.lf 29657131 29904647)))) (.spT (.spC (.spT (.spC (.spT (.lf 14020688 14020688) (.lf 15392823 15505254)) (.spT (.lf 14013022 14013022) (.lf 15385307 15497738))) (.lf 21188828 21188828)) (.spT (.spC (.spT (.lf 14005394 14005394) (.lf 15385307 15497752)) (.spT (.lf 13997802 13997802) (.lf 15377794 15490240))) (.lf 21182645 21182645))) (.spC (.spT (.lf 26926410 26926410) (.lf 29671612 29911288)) (.spT (.lf 26927487 26927487) (.lf 29686093 29911288)))))) = true) :=
  ⟨c4_B0b_sub_173, c4_B0b_sub_174, c4_B0b_sub_175, c4_B0b_sub_176⟩
