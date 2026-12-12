-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P09_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:31.484005+00:00
-- url     : https://prove2.me/submissions/bd7a397e-7e88-4777-90b5-8e0a63d8427d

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_169_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40257667 40257667) (.lf 45098058 45586280)) (.spT (.lf 40227300 40227300) (.lf 45076048 45542260))) (.spC (.spT (.lf 40197963 40197963) (.lf 45054038 45498251)) (.spT (.lf 40169651 40169651) (.lf 45010061 45454275)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40142360 40142360) (.lf 44988095 45410341)) (.spT (.lf 40116085 40116085) (.lf 44966128 45366407))) (.spC (.spT (.lf 40090820 40090820) (.lf 44944182 45344451)) (.spT (.lf 40066562 40066562) (.lf 44922237 45300560)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40043307 40043307) (.lf 44922290 45278732)) (.spT (.lf 40021050 40021050) (.lf 44900366 45234884))) (.spC (.spT (.lf 39999788 39999788) (.lf 44878453 45212982)) (.spT (.lf 39979516 39979516) (.lf 44856540 45169155)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39960233 39960233) (.lf 44856540 45147253)) (.spT (.lf 39941933 39941933) (.lf 44834648 45125361))) (.spC (.spT (.lf 39924615 39924615) (.lf 44834637 45103458)) (.spT (.lf 39908275 39908275) (.lf 44812756 45059696)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39892911 39892911) (.lf 44812841 45037910)) (.spT (.lf 39878519 39878519) (.lf 44790971 45016040))) (.spC (.spT (.lf 39865097 39865097) (.lf 44790971 44994180)) (.spT (.lf 39852644 39852644) (.lf 44790971 44972309)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39841157 39841157) (.lf 44769111 44950460)) (.spT (.lf 39830634 39830634) (.lf 44769111 44928600))) (.spC (.spT (.lf 39821073 39821073) (.lf 44769111 44906740)) (.spT (.lf 39812472 39812472) (.lf 44769111 44906740)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39804831 39804831) (.lf 44769111 44884880)) (.spT (.lf 39798148 39798148) (.lf 44769111 44863020))) (.spC (.spT (.lf 39792422 39792422) (.lf 44769111 44841160)) (.spT (.lf 39787651 39787651) (.lf 44769111 44841160)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_169_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39783836 39783836) (.lf 44769100 44819300)) (.spT (.lf 39780975 39780975) (.lf 44769100 44819300))) (.spC (.spT (.lf 39779068 39779068) (.lf 44790971 44797430)) (.spT (.lf 39778114 39778114) (.lf 44790971 44797430)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_169 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40257667 40257667) (.lf 45098058 45586280)) (.spT (.lf 40227300 40227300) (.lf 45076048 45542260))) (.spC (.spT (.lf 40197963 40197963) (.lf 45054038 45498251)) (.spT (.lf 40169651 40169651) (.lf 45010061 45454275)))) (.spC (.spC (.spT (.lf 40142360 40142360) (.lf 44988095 45410341)) (.spT (.lf 40116085 40116085) (.lf 44966128 45366407))) (.spC (.spT (.lf 40090820 40090820) (.lf 44944182 45344451)) (.spT (.lf 40066562 40066562) (.lf 44922237 45300560))))) (.spC (.spC (.spC (.spT (.lf 40043307 40043307) (.lf 44922290 45278732)) (.spT (.lf 40021050 40021050) (.lf 44900366 45234884))) (.spC (.spT (.lf 39999788 39999788) (.lf 44878453 45212982)) (.spT (.lf 39979516 39979516) (.lf 44856540 45169155)))) (.spC (.spC (.spT (.lf 39960233 39960233) (.lf 44856540 45147253)) (.spT (.lf 39941933 39941933) (.lf 44834648 45125361))) (.spC (.spT (.lf 39924615 39924615) (.lf 44834637 45103458)) (.spT (.lf 39908275 39908275) (.lf 44812756 45059696)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39892911 39892911) (.lf 44812841 45037910)) (.spT (.lf 39878519 39878519) (.lf 44790971 45016040))) (.spC (.spT (.lf 39865097 39865097) (.lf 44790971 44994180)) (.spT (.lf 39852644 39852644) (.lf 44790971 44972309)))) (.spC (.spC (.spT (.lf 39841157 39841157) (.lf 44769111 44950460)) (.spT (.lf 39830634 39830634) (.lf 44769111 44928600))) (.spC (.spT (.lf 39821073 39821073) (.lf 44769111 44906740)) (.spT (.lf 39812472 39812472) (.lf 44769111 44906740))))) (.spC (.spC (.spC (.spT (.lf 39804831 39804831) (.lf 44769111 44884880)) (.spT (.lf 39798148 39798148) (.lf 44769111 44863020))) (.spC (.spT (.lf 39792422 39792422) (.lf 44769111 44841160)) (.spT (.lf 39787651 39787651) (.lf 44769111 44841160)))) (.spC (.spC (.spT (.lf 39783836 39783836) (.lf 44769100 44819300)) (.spT (.lf 39780975 39780975) (.lf 44769100 44819300))) (.spC (.spT (.lf 39779068 39779068) (.lf 44790971 44797430)) (.spT (.lf 39778114 39778114) (.lf 44790971 44797430))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B1b_sub_169_p0 c4_B1b_sub_169_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B1b_sub_169_p2 c4_B1b_sub_169_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B1b_sub_169_p4 c4_B1b_sub_169_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B1b_sub_169_p6 c4_B1b_sub_169_p7)))

private theorem c4_B1b_sub_170_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69237738 69237738) (.lf 91202758 91202758)) (.spT (.lf 69018855 69018855) (.lf 90914437 90914437))) (.spC (.spT (.lf 68808562 68808562) (.lf 90637430 90637430)) (.spT (.lf 68606692 68606692) (.lf 90371519 90371519)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68413087 68413087) (.lf 90116495 90116495)) (.spT (.lf 68227598 68227598) (.lf 89872161 89872161))) (.spC (.spT (.lf 68050082 68050082) (.lf 89638330 89638330)) (.spT (.lf 67880406 67880406) (.lf 89414826 89414826)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67718442 67718442) (.lf 89201480 89201480)) (.spT (.lf 67564069 67564069) (.lf 88998133 88998133))) (.spC (.spT (.lf 67417173 67417173) (.lf 88804636 88804636)) (.spT (.lf 67277647 67277647) (.lf 88620846 88620846)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67145389 67145389) (.lf 88446631 88446631)) (.spT (.lf 67020304 67020304) (.lf 88281864 88281864))) (.spC (.spT (.lf 66902303 66902303) (.lf 88126428 88126428)) (.spT (.lf 66791301 66791301) (.lf 87980212 87980212)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66687220 66687220) (.lf 87843113 87843113)) (.spT (.lf 66589987 66589987) (.lf 87715034 87715034))) (.spC (.spT (.lf 66499534 66499534) (.lf 87595886 87595886)) (.spT (.lf 66415799 66415799) (.lf 87485585 87485585)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66338722 66338722) (.lf 87384057 87384057)) (.spT (.lf 66268252 66268252) (.lf 87291230 87291230))) (.spC (.spT (.lf 66204339 66204339) (.lf 87207042 87207042)) (.spT (.lf 66146940 66146940) (.lf 87131434 87131434)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66096017 66096017) (.lf 87064356 87064356)) (.spT (.lf 66051534 66051534) (.lf 87005760 87005760))) (.spC (.spT (.lf 66013461 66013461) (.lf 86955609 86955609)) (.spT (.lf 65981772 65981772) (.lf 86913868 86913868)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_170_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65956447 65956447) (.lf 86880509 86880509)) (.spT (.lf 65937468 65937468) (.lf 86855509 86855509))) (.spC (.spT (.lf 65924823 65924823) (.lf 86838852 86838852)) (.spT (.lf 65918502 65918502) (.lf 86830526 86830526)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_170 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 69237738 69237738) (.lf 91202758 91202758)) (.spT (.lf 69018855 69018855) (.lf 90914437 90914437))) (.spC (.spT (.lf 68808562 68808562) (.lf 90637430 90637430)) (.spT (.lf 68606692 68606692) (.lf 90371519 90371519)))) (.spC (.spC (.spT (.lf 68413087 68413087) (.lf 90116495 90116495)) (.spT (.lf 68227598 68227598) (.lf 89872161 89872161))) (.spC (.spT (.lf 68050082 68050082) (.lf 89638330 89638330)) (.spT (.lf 67880406 67880406) (.lf 89414826 89414826))))) (.spC (.spC (.spC (.spT (.lf 67718442 67718442) (.lf 89201480 89201480)) (.spT (.lf 67564069 67564069) (.lf 88998133 88998133))) (.spC (.spT (.lf 67417173 67417173) (.lf 88804636 88804636)) (.spT (.lf 67277647 67277647) (.lf 88620846 88620846)))) (.spC (.spC (.spT (.lf 67145389 67145389) (.lf 88446631 88446631)) (.spT (.lf 67020304 67020304) (.lf 88281864 88281864))) (.spC (.spT (.lf 66902303 66902303) (.lf 88126428 88126428)) (.spT (.lf 66791301 66791301) (.lf 87980212 87980212)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66687220 66687220) (.lf 87843113 87843113)) (.spT (.lf 66589987 66589987) (.lf 87715034 87715034))) (.spC (.spT (.lf 66499534 66499534) (.lf 87595886 87595886)) (.spT (.lf 66415799 66415799) (.lf 87485585 87485585)))) (.spC (.spC (.spT (.lf 66338722 66338722) (.lf 87384057 87384057)) (.spT (.lf 66268252 66268252) (.lf 87291230 87291230))) (.spC (.spT (.lf 66204339 66204339) (.lf 87207042 87207042)) (.spT (.lf 66146940 66146940) (.lf 87131434 87131434))))) (.spC (.spC (.spC (.spT (.lf 66096017 66096017) (.lf 87064356 87064356)) (.spT (.lf 66051534 66051534) (.lf 87005760 87005760))) (.spC (.spT (.lf 66013461 66013461) (.lf 86955609 86955609)) (.spT (.lf 65981772 65981772) (.lf 86913868 86913868)))) (.spC (.spC (.spT (.lf 65956447 65956447) (.lf 86880509 86880509)) (.spT (.lf 65937468 65937468) (.lf 86855509 86855509))) (.spC (.spT (.lf 65924823 65924823) (.lf 86838852 86838852)) (.spT (.lf 65918502 65918502) (.lf 86830526 86830526))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B1b_sub_170_p0 c4_B1b_sub_170_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B1b_sub_170_p2 c4_B1b_sub_170_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B1b_sub_170_p4 c4_B1b_sub_170_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B1b_sub_170_p6 c4_B1b_sub_170_p7)))

private theorem c4_B1b_sub_171_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113167778 113167778) (.lf 121976496 124915212)) (.spT (.lf 112810019 112810019) (.lf 121619143 124438742))) (.lf 167812019 167812019)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112466299 112466299) (.lf 121322626 124054929)) (.spT (.lf 112136346 112136346) (.lf 120967188 123581012))) (.lf 166790910 166790910)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111819902 111819902) (.lf 120733277 123238851)) (.spT (.lf 111516724 111516724) (.lf 120438374 122825986))) (.lf 165850835 165850835)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111226578 111226578) (.lf 120144909 122514354)) (.spT (.lf 110949245 110949245) (.lf 119851443 122103502))) (.lf 164988887 164988887)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110684518 110684518) (.lf 119680805 121836961)) (.spT (.lf 110432198 110432198) (.lf 119388473 121486163))) (.lf 164202450 164202450)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110192099 110192099) (.lf 119214270 121166130)) (.spT (.lf 109964046 109964046) (.lf 118981202 120874795))) (.lf 163489180 163489180)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109747873 109747873) (.lf 118882112 120612625)) (.spT (.lf 109543424 109543424) (.lf 118650373 120322952))) (.lf 162846989 162846989)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109350554 109350554) (.lf 118476851 120051671)) (.spT (.lf 109169123 109169123) (.lf 118361264 119820496))) (.lf 162274022 162274022)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p8 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108999005 108999005) (.lf 118196418 119573095)) (.spT (.lf 108840080 108840080) (.lf 118081104 119342467))) (.lf 161768649 161768649)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p9 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108692237 108692237) (.lf 117965791 119186900)) (.spT (.lf 108555372 108555372) (.lf 117850702 118956722))) (.lf 161329447 161329447)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p10 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108429392 108429392) (.lf 117735838 118821988)) (.spT (.lf 108314209 108314209) (.lf 117678406 118592259))) (.lf 160955196 160955196)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p11 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108209745 108209745) (.lf 117620861 118504369)) (.spT (.lf 108115928 108115928) (.lf 117563485 118332241))) (.lf 160644862 160644862)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p12 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108032694 108032694) (.lf 117506333 118160315)) (.spT (.lf 107959987 107959987) (.lf 117506333 118045675))) (.lf 160397599 160397599)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p13 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107897758 107897758) (.lf 117449013 117947770)) (.spT (.lf 107845964 107845964) (.lf 117449013 117833129))) (.lf 160212733 160212733)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p14 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107804570 107804570) (.lf 117449013 117745370)) (.spT (.lf 107773550 107773550) (.lf 117449013 117688050))) (.lf 160089765 160089765)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_171_p15 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107752881 107752881) (.lf 117449013 117600319)) (.spT (.lf 107742550 107742550) (.lf 117506361 117542971))) (.lf 160028363 160028363)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_171 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 113167778 113167778) (.lf 121976496 124915212)) (.spT (.lf 112810019 112810019) (.lf 121619143 124438742))) (.lf 167812019 167812019)) (.spT (.spC (.spT (.lf 112466299 112466299) (.lf 121322626 124054929)) (.spT (.lf 112136346 112136346) (.lf 120967188 123581012))) (.lf 166790910 166790910))) (.spC (.spT (.spC (.spT (.lf 111819902 111819902) (.lf 120733277 123238851)) (.spT (.lf 111516724 111516724) (.lf 120438374 122825986))) (.lf 165850835 165850835)) (.spT (.spC (.spT (.lf 111226578 111226578) (.lf 120144909 122514354)) (.spT (.lf 110949245 110949245) (.lf 119851443 122103502))) (.lf 164988887 164988887)))) (.spC (.spC (.spT (.spC (.spT (.lf 110684518 110684518) (.lf 119680805 121836961)) (.spT (.lf 110432198 110432198) (.lf 119388473 121486163))) (.lf 164202450 164202450)) (.spT (.spC (.spT (.lf 110192099 110192099) (.lf 119214270 121166130)) (.spT (.lf 109964046 109964046) (.lf 118981202 120874795))) (.lf 163489180 163489180))) (.spC (.spT (.spC (.spT (.lf 109747873 109747873) (.lf 118882112 120612625)) (.spT (.lf 109543424 109543424) (.lf 118650373 120322952))) (.lf 162846989 162846989)) (.spT (.spC (.spT (.lf 109350554 109350554) (.lf 118476851 120051671)) (.spT (.lf 109169123 109169123) (.lf 118361264 119820496))) (.lf 162274022 162274022))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 108999005 108999005) (.lf 118196418 119573095)) (.spT (.lf 108840080 108840080) (.lf 118081104 119342467))) (.lf 161768649 161768649)) (.spT (.spC (.spT (.lf 108692237 108692237) (.lf 117965791 119186900)) (.spT (.lf 108555372 108555372) (.lf 117850702 118956722))) (.lf 161329447 161329447))) (.spC (.spT (.spC (.spT (.lf 108429392 108429392) (.lf 117735838 118821988)) (.spT (.lf 108314209 108314209) (.lf 117678406 118592259))) (.lf 160955196 160955196)) (.spT (.spC (.spT (.lf 108209745 108209745) (.lf 117620861 118504369)) (.spT (.lf 108115928 108115928) (.lf 117563485 118332241))) (.lf 160644862 160644862)))) (.spC (.spC (.spT (.spC (.spT (.lf 108032694 108032694) (.lf 117506333 118160315)) (.spT (.lf 107959987 107959987) (.lf 117506333 118045675))) (.lf 160397599 160397599)) (.spT (.spC (.spT (.lf 107897758 107897758) (.lf 117449013 117947770)) (.spT (.lf 107845964 107845964) (.lf 117449013 117833129))) (.lf 160212733 160212733))) (.spC (.spT (.spC (.spT (.lf 107804570 107804570) (.lf 117449013 117745370)) (.spT (.lf 107773550 107773550) (.lf 117449013 117688050))) (.lf 160089765 160089765)) (.spT (.spC (.spT (.lf 107752881 107752881) (.lf 117449013 117600319)) (.spT (.lf 107742550 107742550) (.lf 117506361 117542971))) (.lf 160028363 160028363)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p0 c4_B1b_sub_171_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p2 c4_B1b_sub_171_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p4 c4_B1b_sub_171_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p6 c4_B1b_sub_171_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p8 c4_B1b_sub_171_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p10 c4_B1b_sub_171_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p12 c4_B1b_sub_171_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B1b_sub_171_p14 c4_B1b_sub_171_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40257667 40257667) (.lf 45098058 45586280)) (.spT (.lf 40227300 40227300) (.lf 45076048 45542260))) (.spC (.spT (.lf 40197963 40197963) (.lf 45054038 45498251)) (.spT (.lf 40169651 40169651) (.lf 45010061 45454275)))) (.spC (.spC (.spT (.lf 40142360 40142360) (.lf 44988095 45410341)) (.spT (.lf 40116085 40116085) (.lf 44966128 45366407))) (.spC (.spT (.lf 40090820 40090820) (.lf 44944182 45344451)) (.spT (.lf 40066562 40066562) (.lf 44922237 45300560))))) (.spC (.spC (.spC (.spT (.lf 40043307 40043307) (.lf 44922290 45278732)) (.spT (.lf 40021050 40021050) (.lf 44900366 45234884))) (.spC (.spT (.lf 39999788 39999788) (.lf 44878453 45212982)) (.spT (.lf 39979516 39979516) (.lf 44856540 45169155)))) (.spC (.spC (.spT (.lf 39960233 39960233) (.lf 44856540 45147253)) (.spT (.lf 39941933 39941933) (.lf 44834648 45125361))) (.spC (.spT (.lf 39924615 39924615) (.lf 44834637 45103458)) (.spT (.lf 39908275 39908275) (.lf 44812756 45059696)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39892911 39892911) (.lf 44812841 45037910)) (.spT (.lf 39878519 39878519) (.lf 44790971 45016040))) (.spC (.spT (.lf 39865097 39865097) (.lf 44790971 44994180)) (.spT (.lf 39852644 39852644) (.lf 44790971 44972309)))) (.spC (.spC (.spT (.lf 39841157 39841157) (.lf 44769111 44950460)) (.spT (.lf 39830634 39830634) (.lf 44769111 44928600))) (.spC (.spT (.lf 39821073 39821073) (.lf 44769111 44906740)) (.spT (.lf 39812472 39812472) (.lf 44769111 44906740))))) (.spC (.spC (.spC (.spT (.lf 39804831 39804831) (.lf 44769111 44884880)) (.spT (.lf 39798148 39798148) (.lf 44769111 44863020))) (.spC (.spT (.lf 39792422 39792422) (.lf 44769111 44841160)) (.spT (.lf 39787651 39787651) (.lf 44769111 44841160)))) (.spC (.spC (.spT (.lf 39783836 39783836) (.lf 44769100 44819300)) (.spT (.lf 39780975 39780975) (.lf 44769100 44819300))) (.spC (.spT (.lf 39779068 39779068) (.lf 44790971 44797430)) (.spT (.lf 39778114 39778114) (.lf 44790971 44797430))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 69237738 69237738) (.lf 91202758 91202758)) (.spT (.lf 69018855 69018855) (.lf 90914437 90914437))) (.spC (.spT (.lf 68808562 68808562) (.lf 90637430 90637430)) (.spT (.lf 68606692 68606692) (.lf 90371519 90371519)))) (.spC (.spC (.spT (.lf 68413087 68413087) (.lf 90116495 90116495)) (.spT (.lf 68227598 68227598) (.lf 89872161 89872161))) (.spC (.spT (.lf 68050082 68050082) (.lf 89638330 89638330)) (.spT (.lf 67880406 67880406) (.lf 89414826 89414826))))) (.spC (.spC (.spC (.spT (.lf 67718442 67718442) (.lf 89201480 89201480)) (.spT (.lf 67564069 67564069) (.lf 88998133 88998133))) (.spC (.spT (.lf 67417173 67417173) (.lf 88804636 88804636)) (.spT (.lf 67277647 67277647) (.lf 88620846 88620846)))) (.spC (.spC (.spT (.lf 67145389 67145389) (.lf 88446631 88446631)) (.spT (.lf 67020304 67020304) (.lf 88281864 88281864))) (.spC (.spT (.lf 66902303 66902303) (.lf 88126428 88126428)) (.spT (.lf 66791301 66791301) (.lf 87980212 87980212)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66687220 66687220) (.lf 87843113 87843113)) (.spT (.lf 66589987 66589987) (.lf 87715034 87715034))) (.spC (.spT (.lf 66499534 66499534) (.lf 87595886 87595886)) (.spT (.lf 66415799 66415799) (.lf 87485585 87485585)))) (.spC (.spC (.spT (.lf 66338722 66338722) (.lf 87384057 87384057)) (.spT (.lf 66268252 66268252) (.lf 87291230 87291230))) (.spC (.spT (.lf 66204339 66204339) (.lf 87207042 87207042)) (.spT (.lf 66146940 66146940) (.lf 87131434 87131434))))) (.spC (.spC (.spC (.spT (.lf 66096017 66096017) (.lf 87064356 87064356)) (.spT (.lf 66051534 66051534) (.lf 87005760 87005760))) (.spC (.spT (.lf 66013461 66013461) (.lf 86955609 86955609)) (.spT (.lf 65981772 65981772) (.lf 86913868 86913868)))) (.spC (.spC (.spT (.lf 65956447 65956447) (.lf 86880509 86880509)) (.spT (.lf 65937468 65937468) (.lf 86855509 86855509))) (.spC (.spT (.lf 65924823 65924823) (.lf 86838852 86838852)) (.spT (.lf 65918502 65918502) (.lf 86830526 86830526))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 113167778 113167778) (.lf 121976496 124915212)) (.spT (.lf 112810019 112810019) (.lf 121619143 124438742))) (.lf 167812019 167812019)) (.spT (.spC (.spT (.lf 112466299 112466299) (.lf 121322626 124054929)) (.spT (.lf 112136346 112136346) (.lf 120967188 123581012))) (.lf 166790910 166790910))) (.spC (.spT (.spC (.spT (.lf 111819902 111819902) (.lf 120733277 123238851)) (.spT (.lf 111516724 111516724) (.lf 120438374 122825986))) (.lf 165850835 165850835)) (.spT (.spC (.spT (.lf 111226578 111226578) (.lf 120144909 122514354)) (.spT (.lf 110949245 110949245) (.lf 119851443 122103502))) (.lf 164988887 164988887)))) (.spC (.spC (.spT (.spC (.spT (.lf 110684518 110684518) (.lf 119680805 121836961)) (.spT (.lf 110432198 110432198) (.lf 119388473 121486163))) (.lf 164202450 164202450)) (.spT (.spC (.spT (.lf 110192099 110192099) (.lf 119214270 121166130)) (.spT (.lf 109964046 109964046) (.lf 118981202 120874795))) (.lf 163489180 163489180))) (.spC (.spT (.spC (.spT (.lf 109747873 109747873) (.lf 118882112 120612625)) (.spT (.lf 109543424 109543424) (.lf 118650373 120322952))) (.lf 162846989 162846989)) (.spT (.spC (.spT (.lf 109350554 109350554) (.lf 118476851 120051671)) (.spT (.lf 109169123 109169123) (.lf 118361264 119820496))) (.lf 162274022 162274022))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 108999005 108999005) (.lf 118196418 119573095)) (.spT (.lf 108840080 108840080) (.lf 118081104 119342467))) (.lf 161768649 161768649)) (.spT (.spC (.spT (.lf 108692237 108692237) (.lf 117965791 119186900)) (.spT (.lf 108555372 108555372) (.lf 117850702 118956722))) (.lf 161329447 161329447))) (.spC (.spT (.spC (.spT (.lf 108429392 108429392) (.lf 117735838 118821988)) (.spT (.lf 108314209 108314209) (.lf 117678406 118592259))) (.lf 160955196 160955196)) (.spT (.spC (.spT (.lf 108209745 108209745) (.lf 117620861 118504369)) (.spT (.lf 108115928 108115928) (.lf 117563485 118332241))) (.lf 160644862 160644862)))) (.spC (.spC (.spT (.spC (.spT (.lf 108032694 108032694) (.lf 117506333 118160315)) (.spT (.lf 107959987 107959987) (.lf 117506333 118045675))) (.lf 160397599 160397599)) (.spT (.spC (.spT (.lf 107897758 107897758) (.lf 117449013 117947770)) (.spT (.lf 107845964 107845964) (.lf 117449013 117833129))) (.lf 160212733 160212733))) (.spC (.spT (.spC (.spT (.lf 107804570 107804570) (.lf 117449013 117745370)) (.spT (.lf 107773550 107773550) (.lf 117449013 117688050))) (.lf 160089765 160089765)) (.spT (.spC (.spT (.lf 107752881 107752881) (.lf 117449013 117600319)) (.spT (.lf 107742550 107742550) (.lf 117506361 117542971))) (.lf 160028363 160028363)))))) = true) :=
  ⟨c4_B1b_sub_169, c4_B1b_sub_170, c4_B1b_sub_171⟩
