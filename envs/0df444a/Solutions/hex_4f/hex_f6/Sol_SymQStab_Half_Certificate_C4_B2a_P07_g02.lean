-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:55.782074+00:00
-- url     : https://prove2.me/submissions/56d3eaf1-8e39-4a1c-a51e-aa8550dfc0bc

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_146_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17324949 17324949) (.lf 19677412 20229601)) (.spT (.lf 17310864 17310864) (.lf 19658158 20210347))) (.lf 30505727 31411764)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17296917 17296917) (.lf 19656110 20198308)) (.spT (.lf 17283106 17283106) (.lf 19636970 20179169))) (.lf 30475965 31369562)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17269430 17269430) (.lf 19627335 20157536)) (.spT (.lf 17255890 17255890) (.lf 19608224 20138424))) (.lf 30431352 31312436)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17242484 17242484) (.lf 19598598 20116801)) (.spT (.lf 17229212 17229212) (.lf 19579515 20097717))) (.lf 30386796 31255369)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17216074 17216074) (.lf 19572060 20095390)) (.spT (.lf 17203068 17203068) (.lf 19552909 20076239))) (.lf 30439964 31198533)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17190193 17190193) (.lf 19550862 20045098)) (.spT (.lf 17177450 17177450) (.lf 19531825 20026062))) (.lf 30312783 31156537)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17164838 17164838) (.lf 19522246 20023540)) (.spT (.lf 17152355 17152355) (.lf 19512742 20004531))) (.lf 30365742 31099706)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17140002 17140002) (.lf 19503181 19992442)) (.spT (.lf 17127778 17127778) (.lf 19484191 19963956))) (.lf 30238857 31057791)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p8 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17115682 17115682) (.lf 19474778 19952247)) (.spT (.lf 17103713 17103713) (.lf 19455815 19933284))) (.lf 30291908 31001481)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p9 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17091872 17091872) (.lf 19455769 19921239)) (.spT (.lf 17080157 17080157) (.lf 19436825 19902295))) (.lf 30262340 30959689)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p10 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17068568 17068568) (.lf 19427292 19880830)) (.spT (.lf 17057105 17057105) (.lf 19417834 19871372))) (.lf 30218047 30903123)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p11 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17045766 17045766) (.lf 19408321 19849883)) (.spT (.lf 17034551 17034551) (.lf 19389422 19840434))) (.lf 30188537 30861412)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p12 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17023460 17023460) (.lf 19389418 19819093)) (.spT (.lf 17012493 17012493) (.lf 19370538 19809653))) (.lf 30159135 30819897)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p13 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17001648 17001648) (.lf 19370492 19807083)) (.spT (.lf 16990925 16990925) (.lf 19351631 19778791))) (.lf 30129697 30778288)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p14 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16980324 16980324) (.lf 19351603 19776241)) (.spT (.lf 16969844 16969844) (.lf 19332760 19747977))) (.lf 30100316 30736748)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_146_p15 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16959485 16959485) (.lf 19332714 19745411)) (.spT (.lf 16949246 16949246) (.lf 19313890 19726587))) (.lf 30070936 30695220)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_146 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17324949 17324949) (.lf 19677412 20229601)) (.spT (.lf 17310864 17310864) (.lf 19658158 20210347))) (.lf 30505727 31411764)) (.spT (.spC (.spT (.lf 17296917 17296917) (.lf 19656110 20198308)) (.spT (.lf 17283106 17283106) (.lf 19636970 20179169))) (.lf 30475965 31369562))) (.spC (.spT (.spC (.spT (.lf 17269430 17269430) (.lf 19627335 20157536)) (.spT (.lf 17255890 17255890) (.lf 19608224 20138424))) (.lf 30431352 31312436)) (.spT (.spC (.spT (.lf 17242484 17242484) (.lf 19598598 20116801)) (.spT (.lf 17229212 17229212) (.lf 19579515 20097717))) (.lf 30386796 31255369)))) (.spC (.spC (.spT (.spC (.spT (.lf 17216074 17216074) (.lf 19572060 20095390)) (.spT (.lf 17203068 17203068) (.lf 19552909 20076239))) (.lf 30439964 31198533)) (.spT (.spC (.spT (.lf 17190193 17190193) (.lf 19550862 20045098)) (.spT (.lf 17177450 17177450) (.lf 19531825 20026062))) (.lf 30312783 31156537))) (.spC (.spT (.spC (.spT (.lf 17164838 17164838) (.lf 19522246 20023540)) (.spT (.lf 17152355 17152355) (.lf 19512742 20004531))) (.lf 30365742 31099706)) (.spT (.spC (.spT (.lf 17140002 17140002) (.lf 19503181 19992442)) (.spT (.lf 17127778 17127778) (.lf 19484191 19963956))) (.lf 30238857 31057791))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17115682 17115682) (.lf 19474778 19952247)) (.spT (.lf 17103713 17103713) (.lf 19455815 19933284))) (.lf 30291908 31001481)) (.spT (.spC (.spT (.lf 17091872 17091872) (.lf 19455769 19921239)) (.spT (.lf 17080157 17080157) (.lf 19436825 19902295))) (.lf 30262340 30959689))) (.spC (.spT (.spC (.spT (.lf 17068568 17068568) (.lf 19427292 19880830)) (.spT (.lf 17057105 17057105) (.lf 19417834 19871372))) (.lf 30218047 30903123)) (.spT (.spC (.spT (.lf 17045766 17045766) (.lf 19408321 19849883)) (.spT (.lf 17034551 17034551) (.lf 19389422 19840434))) (.lf 30188537 30861412)))) (.spC (.spC (.spT (.spC (.spT (.lf 17023460 17023460) (.lf 19389418 19819093)) (.spT (.lf 17012493 17012493) (.lf 19370538 19809653))) (.lf 30159135 30819897)) (.spT (.spC (.spT (.lf 17001648 17001648) (.lf 19370492 19807083)) (.spT (.lf 16990925 16990925) (.lf 19351631 19778791))) (.lf 30129697 30778288))) (.spC (.spT (.spC (.spT (.lf 16980324 16980324) (.lf 19351603 19776241)) (.spT (.lf 16969844 16969844) (.lf 19332760 19747977))) (.lf 30100316 30736748)) (.spT (.spC (.spT (.lf 16959485 16959485) (.lf 19332714 19745411)) (.spT (.lf 16949246 16949246) (.lf 19313890 19726587))) (.lf 30070936 30695220)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p0 c4_B2a_sub_146_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p2 c4_B2a_sub_146_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p4 c4_B2a_sub_146_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p6 c4_B2a_sub_146_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p8 c4_B2a_sub_146_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p10 c4_B2a_sub_146_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p12 c4_B2a_sub_146_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B2a_sub_146_p14 c4_B2a_sub_146_p15))))

private theorem c4_B2a_sub_147_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16939127 16939127) (.lf 19314163 19715137)) (.spT (.lf 16929127 16929127) (.lf 19295356 19696331))) (.lf 30042080 30654438)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16919246 16919246) (.lf 19295310 19684367)) (.spT (.lf 16909483 16909483) (.lf 19276522 19665579))) (.lf 29964659 30564893)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16899838 16899838) (.lf 19268213 19654707)) (.spT (.lf 16890310 16890310) (.lf 19268213 19645299))) (.lf 29935404 30523508)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16880900 16880900) (.lf 19249397 19623981)) (.spT (.lf 16871606 16871606) (.lf 19239997 19614582))) (.lf 29906170 30482167)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16862428 16862428) (.lf 19230694 19602771)) (.spT (.lf 16853366 16853366) (.lf 19230694 19593381))) (.lf 29877114 30441017)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16844419 16844419) (.lf 19221309 19581449)) (.spT (.lf 16835588 16835588) (.lf 19211924 19562678))) (.lf 29862533 30414406)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16826870 16826870) (.lf 19202538 19550788)) (.spT (.lf 16818267 16818267) (.lf 19193162 19541412))) (.lf 29833370 30373166)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16809777 16809777) (.lf 19193162 19532138)) (.spT (.lf 16801401 16801401) (.lf 19183795 19522771))) (.lf 29804250 30343953)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p8 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16793138 16793138) (.lf 19174299 19508074)) (.spT (.lf 16784987 16784987) (.lf 19164937 19489349))) (.lf 29789498 30305175)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p9 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16776949 16776949) (.lf 19155584 19480089)) (.spT (.lf 16769022 16769022) (.lf 19155584 19470736))) (.lf 29760421 30276004)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p10 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16761207 16761207) (.lf 19146226 19456254)) (.spT (.lf 16753503 16753503) (.lf 19136877 19446905))) (.lf 29745882 30237546)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p11 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16745910 16745910) (.lf 19127537 19437649)) (.spT (.lf 16738428 16738428) (.lf 19127537 19428310))) (.lf 29716847 30208418)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p12 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16731055 16731055) (.lf 19118234 19416463)) (.spT (.lf 16723792 16723792) (.lf 19108899 19407128))) (.lf 29702394 30181993)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p13 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16716639 16716639) (.lf 19108904 19392678)) (.spT (.lf 16709595 16709595) (.lf 19099573 19383348))) (.lf 29687898 30143624)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p14 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16702660 16702660) (.lf 19090252 19374101)) (.spT (.lf 16695833 16695833) (.lf 19090252 19364780))) (.lf 29658920 30114553)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_147_p15 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16689115 16689115) (.lf 19080930 19352916)) (.spT (.lf 16682505 16682505) (.lf 19080930 19343599))) (.lf 29644438 30088123)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_147 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16939127 16939127) (.lf 19314163 19715137)) (.spT (.lf 16929127 16929127) (.lf 19295356 19696331))) (.lf 30042080 30654438)) (.spT (.spC (.spT (.lf 16919246 16919246) (.lf 19295310 19684367)) (.spT (.lf 16909483 16909483) (.lf 19276522 19665579))) (.lf 29964659 30564893))) (.spC (.spT (.spC (.spT (.lf 16899838 16899838) (.lf 19268213 19654707)) (.spT (.lf 16890310 16890310) (.lf 19268213 19645299))) (.lf 29935404 30523508)) (.spT (.spC (.spT (.lf 16880900 16880900) (.lf 19249397 19623981)) (.spT (.lf 16871606 16871606) (.lf 19239997 19614582))) (.lf 29906170 30482167)))) (.spC (.spC (.spT (.spC (.spT (.lf 16862428 16862428) (.lf 19230694 19602771)) (.spT (.lf 16853366 16853366) (.lf 19230694 19593381))) (.lf 29877114 30441017)) (.spT (.spC (.spT (.lf 16844419 16844419) (.lf 19221309 19581449)) (.spT (.lf 16835588 16835588) (.lf 19211924 19562678))) (.lf 29862533 30414406))) (.spC (.spT (.spC (.spT (.lf 16826870 16826870) (.lf 19202538 19550788)) (.spT (.lf 16818267 16818267) (.lf 19193162 19541412))) (.lf 29833370 30373166)) (.spT (.spC (.spT (.lf 16809777 16809777) (.lf 19193162 19532138)) (.spT (.lf 16801401 16801401) (.lf 19183795 19522771))) (.lf 29804250 30343953))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16793138 16793138) (.lf 19174299 19508074)) (.spT (.lf 16784987 16784987) (.lf 19164937 19489349))) (.lf 29789498 30305175)) (.spT (.spC (.spT (.lf 16776949 16776949) (.lf 19155584 19480089)) (.spT (.lf 16769022 16769022) (.lf 19155584 19470736))) (.lf 29760421 30276004))) (.spC (.spT (.spC (.spT (.lf 16761207 16761207) (.lf 19146226 19456254)) (.spT (.lf 16753503 16753503) (.lf 19136877 19446905))) (.lf 29745882 30237546)) (.spT (.spC (.spT (.lf 16745910 16745910) (.lf 19127537 19437649)) (.spT (.lf 16738428 16738428) (.lf 19127537 19428310))) (.lf 29716847 30208418)))) (.spC (.spC (.spT (.spC (.spT (.lf 16731055 16731055) (.lf 19118234 19416463)) (.spT (.lf 16723792 16723792) (.lf 19108899 19407128))) (.lf 29702394 30181993)) (.spT (.spC (.spT (.lf 16716639 16716639) (.lf 19108904 19392678)) (.spT (.lf 16709595 16709595) (.lf 19099573 19383348))) (.lf 29687898 30143624))) (.spC (.spT (.spC (.spT (.lf 16702660 16702660) (.lf 19090252 19374101)) (.spT (.lf 16695833 16695833) (.lf 19090252 19364780))) (.lf 29658920 30114553)) (.spT (.spC (.spT (.lf 16689115 16689115) (.lf 19080930 19352916)) (.spT (.lf 16682505 16682505) (.lf 19080930 19343599))) (.lf 29644438 30088123)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p0 c4_B2a_sub_147_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p2 c4_B2a_sub_147_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p4 c4_B2a_sub_147_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p6 c4_B2a_sub_147_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p8 c4_B2a_sub_147_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p10 c4_B2a_sub_147_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p12 c4_B2a_sub_147_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B2a_sub_147_p14 c4_B2a_sub_147_p15))))

private theorem c4_B2a_sub_148_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16676002 16676002) (.lf 19073004 19333703)) (.spT (.lf 16669606 16669606) (.lf 19063691 19324390))) (.lf 29632124 30064451)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16663318 16663318) (.lf 19063696 19321855)) (.spT (.lf 16657137 16657137) (.lf 19054388 19303239))) (.lf 29617662 29990518)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16651062 16651062) (.lf 19054388 19300706)) (.spT (.lf 16645093 16645093) (.lf 19045084 19291402))) (.lf 29603201 29964159)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16639230 16639230) (.lf 19045088 19280563)) (.spT (.lf 16633474 16633474) (.lf 19045088 19271264))) (.lf 29588753 29937815)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16627822 16627822) (.lf 19035789 19259434)) (.spT (.lf 16622276 16622276) (.lf 19035789 19259434))) (.lf 29574305 29911482)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16616835 16616835) (.lf 19026498 19247605)) (.spT (.lf 16611499 16611499) (.lf 19017208 19238314))) (.lf 29559872 29885164)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16606267 16606267) (.lf 19017213 19226496)) (.spT (.lf 16601140 16601140) (.lf 19017213 19226496))) (.lf 29545445 29858864)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16596117 16596117) (.lf 19007927 19217238)) (.spT (.lf 16591197 16591197) (.lf 19007927 19207957))) (.lf 29531019 29844414)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p8 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16586382 16586382) (.lf 19007945 19202837)) (.spT (.lf 16581670 16581670) (.lf 18998664 19193556))) (.lf 29531047 29820741)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p9 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16577061 16577061) (.lf 18998668 19184307)) (.spT (.lf 16572555 16572555) (.lf 18989392 19175030))) (.lf 29516634 29806306)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p10 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16568152 16568152) (.lf 18989392 19172479)) (.spT (.lf 16563852 16563852) (.lf 18989392 19163207))) (.lf 29502222 29780020)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p11 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16559654 16559654) (.lf 18980120 19151368)) (.spT (.lf 16555559 16555559) (.lf 18980120 19151368))) (.lf 29502222 29768181)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p12 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16551566 16551566) (.lf 18980115 19139548)) (.spT (.lf 16547675 16547675) (.lf 18980115 19139548))) (.lf 29487810 29741907)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p13 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16543885 16543885) (.lf 18970847 19127715)) (.spT (.lf 16540198 16540198) (.lf 18970847 19118448))) (.lf 29487810 29730074)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p14 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16536612 16536612) (.lf 18970852 19115911)) (.spT (.lf 16533127 16533127) (.lf 18970852 19106648))) (.lf 29473418 29703832)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_148_p15 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16529743 16529743) (.lf 18970852 19104084)) (.spT (.lf 16526461 16526461) (.lf 18961589 19094821))) (.lf 29473418 29692005)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_148 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16676002 16676002) (.lf 19073004 19333703)) (.spT (.lf 16669606 16669606) (.lf 19063691 19324390))) (.lf 29632124 30064451)) (.spT (.spC (.spT (.lf 16663318 16663318) (.lf 19063696 19321855)) (.spT (.lf 16657137 16657137) (.lf 19054388 19303239))) (.lf 29617662 29990518))) (.spC (.spT (.spC (.spT (.lf 16651062 16651062) (.lf 19054388 19300706)) (.spT (.lf 16645093 16645093) (.lf 19045084 19291402))) (.lf 29603201 29964159)) (.spT (.spC (.spT (.lf 16639230 16639230) (.lf 19045088 19280563)) (.spT (.lf 16633474 16633474) (.lf 19045088 19271264))) (.lf 29588753 29937815)))) (.spC (.spC (.spT (.spC (.spT (.lf 16627822 16627822) (.lf 19035789 19259434)) (.spT (.lf 16622276 16622276) (.lf 19035789 19259434))) (.lf 29574305 29911482)) (.spT (.spC (.spT (.lf 16616835 16616835) (.lf 19026498 19247605)) (.spT (.lf 16611499 16611499) (.lf 19017208 19238314))) (.lf 29559872 29885164))) (.spC (.spT (.spC (.spT (.lf 16606267 16606267) (.lf 19017213 19226496)) (.spT (.lf 16601140 16601140) (.lf 19017213 19226496))) (.lf 29545445 29858864)) (.spT (.spC (.spT (.lf 16596117 16596117) (.lf 19007927 19217238)) (.spT (.lf 16591197 16591197) (.lf 19007927 19207957))) (.lf 29531019 29844414))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16586382 16586382) (.lf 19007945 19202837)) (.spT (.lf 16581670 16581670) (.lf 18998664 19193556))) (.lf 29531047 29820741)) (.spT (.spC (.spT (.lf 16577061 16577061) (.lf 18998668 19184307)) (.spT (.lf 16572555 16572555) (.lf 18989392 19175030))) (.lf 29516634 29806306))) (.spC (.spT (.spC (.spT (.lf 16568152 16568152) (.lf 18989392 19172479)) (.spT (.lf 16563852 16563852) (.lf 18989392 19163207))) (.lf 29502222 29780020)) (.spT (.spC (.spT (.lf 16559654 16559654) (.lf 18980120 19151368)) (.spT (.lf 16555559 16555559) (.lf 18980120 19151368))) (.lf 29502222 29768181)))) (.spC (.spC (.spT (.spC (.spT (.lf 16551566 16551566) (.lf 18980115 19139548)) (.spT (.lf 16547675 16547675) (.lf 18980115 19139548))) (.lf 29487810 29741907)) (.spT (.spC (.spT (.lf 16543885 16543885) (.lf 18970847 19127715)) (.spT (.lf 16540198 16540198) (.lf 18970847 19118448))) (.lf 29487810 29730074))) (.spC (.spT (.spC (.spT (.lf 16536612 16536612) (.lf 18970852 19115911)) (.spT (.lf 16533127 16533127) (.lf 18970852 19106648))) (.lf 29473418 29703832)) (.spT (.spC (.spT (.lf 16529743 16529743) (.lf 18970852 19104084)) (.spT (.lf 16526461 16526461) (.lf 18961589 19094821))) (.lf 29473418 29692005)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p0 c4_B2a_sub_148_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p2 c4_B2a_sub_148_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p4 c4_B2a_sub_148_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p6 c4_B2a_sub_148_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p8 c4_B2a_sub_148_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p10 c4_B2a_sub_148_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p12 c4_B2a_sub_148_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B2a_sub_148_p14 c4_B2a_sub_148_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17324949 17324949) (.lf 19677412 20229601)) (.spT (.lf 17310864 17310864) (.lf 19658158 20210347))) (.lf 30505727 31411764)) (.spT (.spC (.spT (.lf 17296917 17296917) (.lf 19656110 20198308)) (.spT (.lf 17283106 17283106) (.lf 19636970 20179169))) (.lf 30475965 31369562))) (.spC (.spT (.spC (.spT (.lf 17269430 17269430) (.lf 19627335 20157536)) (.spT (.lf 17255890 17255890) (.lf 19608224 20138424))) (.lf 30431352 31312436)) (.spT (.spC (.spT (.lf 17242484 17242484) (.lf 19598598 20116801)) (.spT (.lf 17229212 17229212) (.lf 19579515 20097717))) (.lf 30386796 31255369)))) (.spC (.spC (.spT (.spC (.spT (.lf 17216074 17216074) (.lf 19572060 20095390)) (.spT (.lf 17203068 17203068) (.lf 19552909 20076239))) (.lf 30439964 31198533)) (.spT (.spC (.spT (.lf 17190193 17190193) (.lf 19550862 20045098)) (.spT (.lf 17177450 17177450) (.lf 19531825 20026062))) (.lf 30312783 31156537))) (.spC (.spT (.spC (.spT (.lf 17164838 17164838) (.lf 19522246 20023540)) (.spT (.lf 17152355 17152355) (.lf 19512742 20004531))) (.lf 30365742 31099706)) (.spT (.spC (.spT (.lf 17140002 17140002) (.lf 19503181 19992442)) (.spT (.lf 17127778 17127778) (.lf 19484191 19963956))) (.lf 30238857 31057791))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17115682 17115682) (.lf 19474778 19952247)) (.spT (.lf 17103713 17103713) (.lf 19455815 19933284))) (.lf 30291908 31001481)) (.spT (.spC (.spT (.lf 17091872 17091872) (.lf 19455769 19921239)) (.spT (.lf 17080157 17080157) (.lf 19436825 19902295))) (.lf 30262340 30959689))) (.spC (.spT (.spC (.spT (.lf 17068568 17068568) (.lf 19427292 19880830)) (.spT (.lf 17057105 17057105) (.lf 19417834 19871372))) (.lf 30218047 30903123)) (.spT (.spC (.spT (.lf 17045766 17045766) (.lf 19408321 19849883)) (.spT (.lf 17034551 17034551) (.lf 19389422 19840434))) (.lf 30188537 30861412)))) (.spC (.spC (.spT (.spC (.spT (.lf 17023460 17023460) (.lf 19389418 19819093)) (.spT (.lf 17012493 17012493) (.lf 19370538 19809653))) (.lf 30159135 30819897)) (.spT (.spC (.spT (.lf 17001648 17001648) (.lf 19370492 19807083)) (.spT (.lf 16990925 16990925) (.lf 19351631 19778791))) (.lf 30129697 30778288))) (.spC (.spT (.spC (.spT (.lf 16980324 16980324) (.lf 19351603 19776241)) (.spT (.lf 16969844 16969844) (.lf 19332760 19747977))) (.lf 30100316 30736748)) (.spT (.spC (.spT (.lf 16959485 16959485) (.lf 19332714 19745411)) (.spT (.lf 16949246 16949246) (.lf 19313890 19726587))) (.lf 30070936 30695220)))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16939127 16939127) (.lf 19314163 19715137)) (.spT (.lf 16929127 16929127) (.lf 19295356 19696331))) (.lf 30042080 30654438)) (.spT (.spC (.spT (.lf 16919246 16919246) (.lf 19295310 19684367)) (.spT (.lf 16909483 16909483) (.lf 19276522 19665579))) (.lf 29964659 30564893))) (.spC (.spT (.spC (.spT (.lf 16899838 16899838) (.lf 19268213 19654707)) (.spT (.lf 16890310 16890310) (.lf 19268213 19645299))) (.lf 29935404 30523508)) (.spT (.spC (.spT (.lf 16880900 16880900) (.lf 19249397 19623981)) (.spT (.lf 16871606 16871606) (.lf 19239997 19614582))) (.lf 29906170 30482167)))) (.spC (.spC (.spT (.spC (.spT (.lf 16862428 16862428) (.lf 19230694 19602771)) (.spT (.lf 16853366 16853366) (.lf 19230694 19593381))) (.lf 29877114 30441017)) (.spT (.spC (.spT (.lf 16844419 16844419) (.lf 19221309 19581449)) (.spT (.lf 16835588 16835588) (.lf 19211924 19562678))) (.lf 29862533 30414406))) (.spC (.spT (.spC (.spT (.lf 16826870 16826870) (.lf 19202538 19550788)) (.spT (.lf 16818267 16818267) (.lf 19193162 19541412))) (.lf 29833370 30373166)) (.spT (.spC (.spT (.lf 16809777 16809777) (.lf 19193162 19532138)) (.spT (.lf 16801401 16801401) (.lf 19183795 19522771))) (.lf 29804250 30343953))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16793138 16793138) (.lf 19174299 19508074)) (.spT (.lf 16784987 16784987) (.lf 19164937 19489349))) (.lf 29789498 30305175)) (.spT (.spC (.spT (.lf 16776949 16776949) (.lf 19155584 19480089)) (.spT (.lf 16769022 16769022) (.lf 19155584 19470736))) (.lf 29760421 30276004))) (.spC (.spT (.spC (.spT (.lf 16761207 16761207) (.lf 19146226 19456254)) (.spT (.lf 16753503 16753503) (.lf 19136877 19446905))) (.lf 29745882 30237546)) (.spT (.spC (.spT (.lf 16745910 16745910) (.lf 19127537 19437649)) (.spT (.lf 16738428 16738428) (.lf 19127537 19428310))) (.lf 29716847 30208418)))) (.spC (.spC (.spT (.spC (.spT (.lf 16731055 16731055) (.lf 19118234 19416463)) (.spT (.lf 16723792 16723792) (.lf 19108899 19407128))) (.lf 29702394 30181993)) (.spT (.spC (.spT (.lf 16716639 16716639) (.lf 19108904 19392678)) (.spT (.lf 16709595 16709595) (.lf 19099573 19383348))) (.lf 29687898 30143624))) (.spC (.spT (.spC (.spT (.lf 16702660 16702660) (.lf 19090252 19374101)) (.spT (.lf 16695833 16695833) (.lf 19090252 19364780))) (.lf 29658920 30114553)) (.spT (.spC (.spT (.lf 16689115 16689115) (.lf 19080930 19352916)) (.spT (.lf 16682505 16682505) (.lf 19080930 19343599))) (.lf 29644438 30088123)))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16676002 16676002) (.lf 19073004 19333703)) (.spT (.lf 16669606 16669606) (.lf 19063691 19324390))) (.lf 29632124 30064451)) (.spT (.spC (.spT (.lf 16663318 16663318) (.lf 19063696 19321855)) (.spT (.lf 16657137 16657137) (.lf 19054388 19303239))) (.lf 29617662 29990518))) (.spC (.spT (.spC (.spT (.lf 16651062 16651062) (.lf 19054388 19300706)) (.spT (.lf 16645093 16645093) (.lf 19045084 19291402))) (.lf 29603201 29964159)) (.spT (.spC (.spT (.lf 16639230 16639230) (.lf 19045088 19280563)) (.spT (.lf 16633474 16633474) (.lf 19045088 19271264))) (.lf 29588753 29937815)))) (.spC (.spC (.spT (.spC (.spT (.lf 16627822 16627822) (.lf 19035789 19259434)) (.spT (.lf 16622276 16622276) (.lf 19035789 19259434))) (.lf 29574305 29911482)) (.spT (.spC (.spT (.lf 16616835 16616835) (.lf 19026498 19247605)) (.spT (.lf 16611499 16611499) (.lf 19017208 19238314))) (.lf 29559872 29885164))) (.spC (.spT (.spC (.spT (.lf 16606267 16606267) (.lf 19017213 19226496)) (.spT (.lf 16601140 16601140) (.lf 19017213 19226496))) (.lf 29545445 29858864)) (.spT (.spC (.spT (.lf 16596117 16596117) (.lf 19007927 19217238)) (.spT (.lf 16591197 16591197) (.lf 19007927 19207957))) (.lf 29531019 29844414))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16586382 16586382) (.lf 19007945 19202837)) (.spT (.lf 16581670 16581670) (.lf 18998664 19193556))) (.lf 29531047 29820741)) (.spT (.spC (.spT (.lf 16577061 16577061) (.lf 18998668 19184307)) (.spT (.lf 16572555 16572555) (.lf 18989392 19175030))) (.lf 29516634 29806306))) (.spC (.spT (.spC (.spT (.lf 16568152 16568152) (.lf 18989392 19172479)) (.spT (.lf 16563852 16563852) (.lf 18989392 19163207))) (.lf 29502222 29780020)) (.spT (.spC (.spT (.lf 16559654 16559654) (.lf 18980120 19151368)) (.spT (.lf 16555559 16555559) (.lf 18980120 19151368))) (.lf 29502222 29768181)))) (.spC (.spC (.spT (.spC (.spT (.lf 16551566 16551566) (.lf 18980115 19139548)) (.spT (.lf 16547675 16547675) (.lf 18980115 19139548))) (.lf 29487810 29741907)) (.spT (.spC (.spT (.lf 16543885 16543885) (.lf 18970847 19127715)) (.spT (.lf 16540198 16540198) (.lf 18970847 19118448))) (.lf 29487810 29730074))) (.spC (.spT (.spC (.spT (.lf 16536612 16536612) (.lf 18970852 19115911)) (.spT (.lf 16533127 16533127) (.lf 18970852 19106648))) (.lf 29473418 29703832)) (.spT (.spC (.spT (.lf 16529743 16529743) (.lf 18970852 19104084)) (.spT (.lf 16526461 16526461) (.lf 18961589 19094821))) (.lf 29473418 29692005)))))) = true) :=
  ⟨c4_B2a_sub_146, c4_B2a_sub_147, c4_B2a_sub_148⟩
