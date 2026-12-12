-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P10_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:35.294923+00:00
-- url     : https://prove2.me/submissions/e9d84ae4-05cd-4fd6-9a4f-832405e80530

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

private theorem c4_B1a_sub_181_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16112504 16112504) (.lf 21295495 21295495)) (.spT (.lf 16111055 16111055) (.lf 21293579 21293579))) (.spC (.spT (.lf 26478485 26478485) (.lf 28977277 29028018)) (.spT (.lf 26476103 26476103) (.lf 28977277 29028018)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16109702 16109702) (.lf 21291791 21291791)) (.spT (.lf 16108447 16108447) (.lf 21290132 21290132))) (.spC (.spT (.lf 26473881 26473881) (.lf 28977270 29013862)) (.spT (.lf 26471817 26471817) (.lf 28977270 29013862)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16107288 16107288) (.lf 21288600 21288600)) (.spT (.lf 16106226 16106226) (.lf 21287196 21287196))) (.spC (.spT (.lf 26469913 26469913) (.lf 28977270 29013867)) (.spT (.lf 26468167 26468167) (.lf 28977270 29013867)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16105260 16105260) (.lf 21285920 21285920)) (.spT (.lf 16104391 16104391) (.lf 21284772 21284772))) (.spC (.spT (.lf 26466581 26466581) (.lf 28977270 29002239)) (.spT (.lf 26465153 26465153) (.lf 28977270 29002239)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16103619 16103619) (.lf 21283751 21283751)) (.spT (.lf 16102944 16102944) (.lf 21282859 21282859))) (.spC (.spT (.lf 26463884 26463884) (.lf 28977270 29002245)) (.spT (.lf 26462774 26462774) (.lf 28977270 29002245)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16102364 16102364) (.lf 21282093 21282093)) (.spT (.lf 16101882 16101882) (.lf 21281456 21281456))) (.spC (.spT (.lf 26461822 26461822) (.lf 28977277 28990624)) (.spT (.lf 26461029 26461029) (.lf 28977277 28990624)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16101496 16101496) (.lf 21280946 21280946)) (.spT (.lf 16101207 16101207) (.lf 21280563 21280563))) (.spC (.spT (.lf 26460395 26460395) (.lf 28977277 28993145)) (.spT (.lf 26459919 26459919) (.lf 28977277 28978995)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_181_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16101014 16101014) (.lf 21280308 21280308)) (.spT (.lf 16100917 16100917) (.lf 21280180 21280180))) (.spC (.spT (.lf 26459602 26459602) (.lf 28977277 28978995)) (.spT (.lf 26459444 26459444) (.lf 28977277 28978995)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_181 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16112504 16112504) (.lf 21295495 21295495)) (.spT (.lf 16111055 16111055) (.lf 21293579 21293579))) (.spC (.spT (.lf 26478485 26478485) (.lf 28977277 29028018)) (.spT (.lf 26476103 26476103) (.lf 28977277 29028018)))) (.spT (.spC (.spT (.lf 16109702 16109702) (.lf 21291791 21291791)) (.spT (.lf 16108447 16108447) (.lf 21290132 21290132))) (.spC (.spT (.lf 26473881 26473881) (.lf 28977270 29013862)) (.spT (.lf 26471817 26471817) (.lf 28977270 29013862))))) (.spC (.spT (.spC (.spT (.lf 16107288 16107288) (.lf 21288600 21288600)) (.spT (.lf 16106226 16106226) (.lf 21287196 21287196))) (.spC (.spT (.lf 26469913 26469913) (.lf 28977270 29013867)) (.spT (.lf 26468167 26468167) (.lf 28977270 29013867)))) (.spT (.spC (.spT (.lf 16105260 16105260) (.lf 21285920 21285920)) (.spT (.lf 16104391 16104391) (.lf 21284772 21284772))) (.spC (.spT (.lf 26466581 26466581) (.lf 28977270 29002239)) (.spT (.lf 26465153 26465153) (.lf 28977270 29002239)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16103619 16103619) (.lf 21283751 21283751)) (.spT (.lf 16102944 16102944) (.lf 21282859 21282859))) (.spC (.spT (.lf 26463884 26463884) (.lf 28977270 29002245)) (.spT (.lf 26462774 26462774) (.lf 28977270 29002245)))) (.spT (.spC (.spT (.lf 16102364 16102364) (.lf 21282093 21282093)) (.spT (.lf 16101882 16101882) (.lf 21281456 21281456))) (.spC (.spT (.lf 26461822 26461822) (.lf 28977277 28990624)) (.spT (.lf 26461029 26461029) (.lf 28977277 28990624))))) (.spC (.spT (.spC (.spT (.lf 16101496 16101496) (.lf 21280946 21280946)) (.spT (.lf 16101207 16101207) (.lf 21280563 21280563))) (.spC (.spT (.lf 26460395 26460395) (.lf 28977277 28993145)) (.spT (.lf 26459919 26459919) (.lf 28977277 28978995)))) (.spT (.spC (.spT (.lf 16101014 16101014) (.lf 21280308 21280308)) (.spT (.lf 16100917 16100917) (.lf 21280180 21280180))) (.spC (.spT (.lf 26459602 26459602) (.lf 28977277 28978995)) (.spT (.lf 26459444 26459444) (.lf 28977277 28978995))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B1a_sub_181_p0 c4_B1a_sub_181_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B1a_sub_181_p2 c4_B1a_sub_181_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B1a_sub_181_p4 c4_B1a_sub_181_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B1a_sub_181_p6 c4_B1a_sub_181_p7)))

private theorem c4_B1a_sub_182_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41425911 41425911) (.lf 46384941 47136451)) (.spT (.lf 41359182 41359182) (.lf 46317060 47045944))) (.spC (.spT (.lf 41293756 41293756) (.lf 46226719 46955591)) (.spT (.lf 41229621 41229621) (.lf 46181575 46887876)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41166763 41166763) (.lf 46113794 46797512)) (.spT (.lf 41105169 41105169) (.lf 46046311 46730029))) (.spC (.spT (.lf 41044829 41044829) (.lf 46001365 46662633)) (.spT (.lf 40985729 40985729) (.lf 45934013 46572831)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40927859 40927859) (.lf 45866832 46505878)) (.spT (.lf 40871208 40871208) (.lf 45822062 46438723))) (.spC (.spT (.lf 40815763 40815763) (.lf 45755016 46371710)) (.spT (.lf 40761516 40761516) (.lf 45710355 46304718)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40708455 40708455) (.lf 45643527 46237890)) (.spT (.lf 40656571 40656571) (.lf 45598975 46171062))) (.spC (.spT (.lf 40605854 40605854) (.lf 45554510 46104386)) (.spT (.lf 40556293 40556293) (.lf 45487812 46037688)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40507881 40507881) (.lf 45444608 45994153)) (.spT (.lf 40460607 40460607) (.lf 45400250 45927617))) (.spC (.spT (.lf 40414464 40414464) (.lf 45355936 45861166)) (.spT (.lf 40369442 40369442) (.lf 45311665 45816895)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40325534 40325534) (.lf 45267436 45750574)) (.spT (.lf 40282731 40282731) (.lf 45223251 45706389))) (.spC (.spT (.lf 40241025 40241025) (.lf 45179110 45640198)) (.spT (.lf 40200410 40200410) (.lf 45135011 45596100)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40160877 40160877) (.lf 45113165 45552118)) (.spT (.lf 40122419 40122419) (.lf 45069131 45508083))) (.spC (.spT (.lf 40085030 40085030) (.lf 45025182 45442150)) (.spT (.lf 40048703 40048703) (.lf 45003208 45398202)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_182_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40013432 40013432) (.lf 44959249 45354242)) (.spT (.lf 39979209 39979209) (.lf 44937307 45310358))) (.spC (.spT (.lf 39946030 39946030) (.lf 44893423 45266485)) (.spT (.lf 39913888 39913888) (.lf 44871513 45222665)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_182 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41425911 41425911) (.lf 46384941 47136451)) (.spT (.lf 41359182 41359182) (.lf 46317060 47045944))) (.spC (.spT (.lf 41293756 41293756) (.lf 46226719 46955591)) (.spT (.lf 41229621 41229621) (.lf 46181575 46887876)))) (.spC (.spC (.spT (.lf 41166763 41166763) (.lf 46113794 46797512)) (.spT (.lf 41105169 41105169) (.lf 46046311 46730029))) (.spC (.spT (.lf 41044829 41044829) (.lf 46001365 46662633)) (.spT (.lf 40985729 40985729) (.lf 45934013 46572831))))) (.spC (.spC (.spC (.spT (.lf 40927859 40927859) (.lf 45866832 46505878)) (.spT (.lf 40871208 40871208) (.lf 45822062 46438723))) (.spC (.spT (.lf 40815763 40815763) (.lf 45755016 46371710)) (.spT (.lf 40761516 40761516) (.lf 45710355 46304718)))) (.spC (.spC (.spT (.lf 40708455 40708455) (.lf 45643527 46237890)) (.spT (.lf 40656571 40656571) (.lf 45598975 46171062))) (.spC (.spT (.lf 40605854 40605854) (.lf 45554510 46104386)) (.spT (.lf 40556293 40556293) (.lf 45487812 46037688)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40507881 40507881) (.lf 45444608 45994153)) (.spT (.lf 40460607 40460607) (.lf 45400250 45927617))) (.spC (.spT (.lf 40414464 40414464) (.lf 45355936 45861166)) (.spT (.lf 40369442 40369442) (.lf 45311665 45816895)))) (.spC (.spC (.spT (.lf 40325534 40325534) (.lf 45267436 45750574)) (.spT (.lf 40282731 40282731) (.lf 45223251 45706389))) (.spC (.spT (.lf 40241025 40241025) (.lf 45179110 45640198)) (.spT (.lf 40200410 40200410) (.lf 45135011 45596100))))) (.spC (.spC (.spC (.spT (.lf 40160877 40160877) (.lf 45113165 45552118)) (.spT (.lf 40122419 40122419) (.lf 45069131 45508083))) (.spC (.spT (.lf 40085030 40085030) (.lf 45025182 45442150)) (.spT (.lf 40048703 40048703) (.lf 45003208 45398202)))) (.spC (.spC (.spT (.lf 40013432 40013432) (.lf 44959249 45354242)) (.spT (.lf 39979209 39979209) (.lf 44937307 45310358))) (.spC (.spT (.lf 39946030 39946030) (.lf 44893423 45266485)) (.spT (.lf 39913888 39913888) (.lf 44871513 45222665))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B1a_sub_182_p0 c4_B1a_sub_182_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B1a_sub_182_p2 c4_B1a_sub_182_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B1a_sub_182_p4 c4_B1a_sub_182_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B1a_sub_182_p6 c4_B1a_sub_182_p7)))

private theorem c4_B1a_sub_183_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39882777 39882777) (.lf 44831697 45183435)) (.spT (.lf 39852693 39852693) (.lf 44809806 45139654))) (.spC (.spT (.lf 39823629 39823629) (.lf 44787948 45117795)) (.spT (.lf 39795581 39795581) (.lf 44766089 45074078)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39768544 39768544) (.lf 44722436 45030447)) (.spT (.lf 39742513 39742513) (.lf 44700599 44986772))) (.spC (.spT (.lf 39717484 39717484) (.lf 44678783 44964946)) (.spT (.lf 39693452 39693452) (.lf 44656968 44921314)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39670413 39670413) (.lf 44635109 44899424)) (.spT (.lf 39648363 39648363) (.lf 44635109 44877629))) (.spC (.spT (.lf 39627299 39627299) (.lf 44613315 44834062)) (.spT (.lf 39607217 39607217) (.lf 44591541 44812288)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39588113 39588113) (.lf 44569757 44790473)) (.spT (.lf 39569984 39569984) (.lf 44569757 44768710))) (.spC (.spT (.lf 39552827 39552827) (.lf 44548006 44746958)) (.spT (.lf 39536639 39536639) (.lf 44526254 44703454)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39521417 39521417) (.lf 44526667 44682338)) (.spT (.lf 39507160 39507160) (.lf 44504936 44660607))) (.spC (.spT (.lf 39493863 39493863) (.lf 44504936 44638876)) (.spT (.lf 39481526 39481526) (.lf 44483205 44617145)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39470145 39470145) (.lf 44483216 44617166)) (.spT (.lf 39459720 39459720) (.lf 44483216 44595446))) (.spC (.spT (.lf 39450248 39450248) (.lf 44461495 44573726)) (.spT (.lf 39441728 39441728) (.lf 44461495 44552016)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39434158 39434158) (.lf 44461506 44552037)) (.spT (.lf 39427537 39427537) (.lf 44461506 44530327))) (.spC (.spT (.lf 39421864 39421864) (.lf 44461506 44530327)) (.spT (.lf 39417138 39417138) (.lf 44461506 44508618)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_183_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39413358 39413358) (.lf 44461506 44508618)) (.spT (.lf 39410524 39410524) (.lf 44461506 44486908))) (.spC (.spT (.lf 39408635 39408635) (.lf 44461495 44486908)) (.spT (.lf 39407690 39407690) (.lf 44483216 44486908)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_183 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39882777 39882777) (.lf 44831697 45183435)) (.spT (.lf 39852693 39852693) (.lf 44809806 45139654))) (.spC (.spT (.lf 39823629 39823629) (.lf 44787948 45117795)) (.spT (.lf 39795581 39795581) (.lf 44766089 45074078)))) (.spC (.spC (.spT (.lf 39768544 39768544) (.lf 44722436 45030447)) (.spT (.lf 39742513 39742513) (.lf 44700599 44986772))) (.spC (.spT (.lf 39717484 39717484) (.lf 44678783 44964946)) (.spT (.lf 39693452 39693452) (.lf 44656968 44921314))))) (.spC (.spC (.spC (.spT (.lf 39670413 39670413) (.lf 44635109 44899424)) (.spT (.lf 39648363 39648363) (.lf 44635109 44877629))) (.spC (.spT (.lf 39627299 39627299) (.lf 44613315 44834062)) (.spT (.lf 39607217 39607217) (.lf 44591541 44812288)))) (.spC (.spC (.spT (.lf 39588113 39588113) (.lf 44569757 44790473)) (.spT (.lf 39569984 39569984) (.lf 44569757 44768710))) (.spC (.spT (.lf 39552827 39552827) (.lf 44548006 44746958)) (.spT (.lf 39536639 39536639) (.lf 44526254 44703454)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39521417 39521417) (.lf 44526667 44682338)) (.spT (.lf 39507160 39507160) (.lf 44504936 44660607))) (.spC (.spT (.lf 39493863 39493863) (.lf 44504936 44638876)) (.spT (.lf 39481526 39481526) (.lf 44483205 44617145)))) (.spC (.spC (.spT (.lf 39470145 39470145) (.lf 44483216 44617166)) (.spT (.lf 39459720 39459720) (.lf 44483216 44595446))) (.spC (.spT (.lf 39450248 39450248) (.lf 44461495 44573726)) (.spT (.lf 39441728 39441728) (.lf 44461495 44552016))))) (.spC (.spC (.spC (.spT (.lf 39434158 39434158) (.lf 44461506 44552037)) (.spT (.lf 39427537 39427537) (.lf 44461506 44530327))) (.spC (.spT (.lf 39421864 39421864) (.lf 44461506 44530327)) (.spT (.lf 39417138 39417138) (.lf 44461506 44508618)))) (.spC (.spC (.spT (.lf 39413358 39413358) (.lf 44461506 44508618)) (.spT (.lf 39410524 39410524) (.lf 44461506 44486908))) (.spC (.spT (.lf 39408635 39408635) (.lf 44461495 44486908)) (.spT (.lf 39407690 39407690) (.lf 44483216 44486908))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B1a_sub_183_p0 c4_B1a_sub_183_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B1a_sub_183_p2 c4_B1a_sub_183_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B1a_sub_183_p4 c4_B1a_sub_183_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B1a_sub_183_p6 c4_B1a_sub_183_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16112504 16112504) (.lf 21295495 21295495)) (.spT (.lf 16111055 16111055) (.lf 21293579 21293579))) (.spC (.spT (.lf 26478485 26478485) (.lf 28977277 29028018)) (.spT (.lf 26476103 26476103) (.lf 28977277 29028018)))) (.spT (.spC (.spT (.lf 16109702 16109702) (.lf 21291791 21291791)) (.spT (.lf 16108447 16108447) (.lf 21290132 21290132))) (.spC (.spT (.lf 26473881 26473881) (.lf 28977270 29013862)) (.spT (.lf 26471817 26471817) (.lf 28977270 29013862))))) (.spC (.spT (.spC (.spT (.lf 16107288 16107288) (.lf 21288600 21288600)) (.spT (.lf 16106226 16106226) (.lf 21287196 21287196))) (.spC (.spT (.lf 26469913 26469913) (.lf 28977270 29013867)) (.spT (.lf 26468167 26468167) (.lf 28977270 29013867)))) (.spT (.spC (.spT (.lf 16105260 16105260) (.lf 21285920 21285920)) (.spT (.lf 16104391 16104391) (.lf 21284772 21284772))) (.spC (.spT (.lf 26466581 26466581) (.lf 28977270 29002239)) (.spT (.lf 26465153 26465153) (.lf 28977270 29002239)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16103619 16103619) (.lf 21283751 21283751)) (.spT (.lf 16102944 16102944) (.lf 21282859 21282859))) (.spC (.spT (.lf 26463884 26463884) (.lf 28977270 29002245)) (.spT (.lf 26462774 26462774) (.lf 28977270 29002245)))) (.spT (.spC (.spT (.lf 16102364 16102364) (.lf 21282093 21282093)) (.spT (.lf 16101882 16101882) (.lf 21281456 21281456))) (.spC (.spT (.lf 26461822 26461822) (.lf 28977277 28990624)) (.spT (.lf 26461029 26461029) (.lf 28977277 28990624))))) (.spC (.spT (.spC (.spT (.lf 16101496 16101496) (.lf 21280946 21280946)) (.spT (.lf 16101207 16101207) (.lf 21280563 21280563))) (.spC (.spT (.lf 26460395 26460395) (.lf 28977277 28993145)) (.spT (.lf 26459919 26459919) (.lf 28977277 28978995)))) (.spT (.spC (.spT (.lf 16101014 16101014) (.lf 21280308 21280308)) (.spT (.lf 16100917 16100917) (.lf 21280180 21280180))) (.spC (.spT (.lf 26459602 26459602) (.lf 28977277 28978995)) (.spT (.lf 26459444 26459444) (.lf 28977277 28978995))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41425911 41425911) (.lf 46384941 47136451)) (.spT (.lf 41359182 41359182) (.lf 46317060 47045944))) (.spC (.spT (.lf 41293756 41293756) (.lf 46226719 46955591)) (.spT (.lf 41229621 41229621) (.lf 46181575 46887876)))) (.spC (.spC (.spT (.lf 41166763 41166763) (.lf 46113794 46797512)) (.spT (.lf 41105169 41105169) (.lf 46046311 46730029))) (.spC (.spT (.lf 41044829 41044829) (.lf 46001365 46662633)) (.spT (.lf 40985729 40985729) (.lf 45934013 46572831))))) (.spC (.spC (.spC (.spT (.lf 40927859 40927859) (.lf 45866832 46505878)) (.spT (.lf 40871208 40871208) (.lf 45822062 46438723))) (.spC (.spT (.lf 40815763 40815763) (.lf 45755016 46371710)) (.spT (.lf 40761516 40761516) (.lf 45710355 46304718)))) (.spC (.spC (.spT (.lf 40708455 40708455) (.lf 45643527 46237890)) (.spT (.lf 40656571 40656571) (.lf 45598975 46171062))) (.spC (.spT (.lf 40605854 40605854) (.lf 45554510 46104386)) (.spT (.lf 40556293 40556293) (.lf 45487812 46037688)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40507881 40507881) (.lf 45444608 45994153)) (.spT (.lf 40460607 40460607) (.lf 45400250 45927617))) (.spC (.spT (.lf 40414464 40414464) (.lf 45355936 45861166)) (.spT (.lf 40369442 40369442) (.lf 45311665 45816895)))) (.spC (.spC (.spT (.lf 40325534 40325534) (.lf 45267436 45750574)) (.spT (.lf 40282731 40282731) (.lf 45223251 45706389))) (.spC (.spT (.lf 40241025 40241025) (.lf 45179110 45640198)) (.spT (.lf 40200410 40200410) (.lf 45135011 45596100))))) (.spC (.spC (.spC (.spT (.lf 40160877 40160877) (.lf 45113165 45552118)) (.spT (.lf 40122419 40122419) (.lf 45069131 45508083))) (.spC (.spT (.lf 40085030 40085030) (.lf 45025182 45442150)) (.spT (.lf 40048703 40048703) (.lf 45003208 45398202)))) (.spC (.spC (.spT (.lf 40013432 40013432) (.lf 44959249 45354242)) (.spT (.lf 39979209 39979209) (.lf 44937307 45310358))) (.spC (.spT (.lf 39946030 39946030) (.lf 44893423 45266485)) (.spT (.lf 39913888 39913888) (.lf 44871513 45222665))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39882777 39882777) (.lf 44831697 45183435)) (.spT (.lf 39852693 39852693) (.lf 44809806 45139654))) (.spC (.spT (.lf 39823629 39823629) (.lf 44787948 45117795)) (.spT (.lf 39795581 39795581) (.lf 44766089 45074078)))) (.spC (.spC (.spT (.lf 39768544 39768544) (.lf 44722436 45030447)) (.spT (.lf 39742513 39742513) (.lf 44700599 44986772))) (.spC (.spT (.lf 39717484 39717484) (.lf 44678783 44964946)) (.spT (.lf 39693452 39693452) (.lf 44656968 44921314))))) (.spC (.spC (.spC (.spT (.lf 39670413 39670413) (.lf 44635109 44899424)) (.spT (.lf 39648363 39648363) (.lf 44635109 44877629))) (.spC (.spT (.lf 39627299 39627299) (.lf 44613315 44834062)) (.spT (.lf 39607217 39607217) (.lf 44591541 44812288)))) (.spC (.spC (.spT (.lf 39588113 39588113) (.lf 44569757 44790473)) (.spT (.lf 39569984 39569984) (.lf 44569757 44768710))) (.spC (.spT (.lf 39552827 39552827) (.lf 44548006 44746958)) (.spT (.lf 39536639 39536639) (.lf 44526254 44703454)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39521417 39521417) (.lf 44526667 44682338)) (.spT (.lf 39507160 39507160) (.lf 44504936 44660607))) (.spC (.spT (.lf 39493863 39493863) (.lf 44504936 44638876)) (.spT (.lf 39481526 39481526) (.lf 44483205 44617145)))) (.spC (.spC (.spT (.lf 39470145 39470145) (.lf 44483216 44617166)) (.spT (.lf 39459720 39459720) (.lf 44483216 44595446))) (.spC (.spT (.lf 39450248 39450248) (.lf 44461495 44573726)) (.spT (.lf 39441728 39441728) (.lf 44461495 44552016))))) (.spC (.spC (.spC (.spT (.lf 39434158 39434158) (.lf 44461506 44552037)) (.spT (.lf 39427537 39427537) (.lf 44461506 44530327))) (.spC (.spT (.lf 39421864 39421864) (.lf 44461506 44530327)) (.spT (.lf 39417138 39417138) (.lf 44461506 44508618)))) (.spC (.spC (.spT (.lf 39413358 39413358) (.lf 44461506 44508618)) (.spT (.lf 39410524 39410524) (.lf 44461506 44486908))) (.spC (.spT (.lf 39408635 39408635) (.lf 44461495 44486908)) (.spT (.lf 39407690 39407690) (.lf 44483216 44486908))))))) = true) :=
  ⟨c4_B1a_sub_181, c4_B1a_sub_182, c4_B1a_sub_183⟩
