-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:15.325658+00:00
-- url     : https://prove2.me/submissions/bddfa239-f781-4674-be37-07e5bd46ae96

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_14_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14384257 26436928) (.lf 17703701 32591731)) (.spT (.lf 14286310 26168851) (.lf 17583150 32281744))) (.spC (.spT (.lf 14168086 25860410) (.lf 17437645 31990832)) (.spT (.lf 13929432 25616652) (.lf 17310363 31702326)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13827882 25265607) (.lf 17184164 31441166)) (.spT (.lf 13600340 25040091) (.lf 17067094 31173578))) (.spC (.spT (.lf 13501111 24827432) (.lf 16942570 30916169)) (.spT (.lf 13415661 24495234) (.lf 16835339 30676960)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p2 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13319315 24289905) (.lf 16714435 30427237)) (.spT (.lf 13241500 24097911) (.lf 16616784 30199387))) (.spC (.spT (.lf 13151320 23784007) (.lf 16503618 29972864)) (.spT (.lf 13074412 23611089) (.lf 16407105 29763754)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p3 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12998298 23423875) (.lf 16311590 29540721)) (.spT (.lf 12808201 23120366) (.lf 16232176 29334246))) (.spC (.spT (.lf 12721142 22957806) (.lf 16121844 29129449)) (.spT (.lf 12646750 22789624) (.lf 16027564 28925176)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p4 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12579517 22622107) (.lf 15942358 28725041)) (.spT (.lf 12394271 22356983) (.lf 15864666 28554119))) (.spC (.spT (.lf 12333857 22201816) (.lf 15787337 28368744)) (.spT (.lf 12261869 22053522) (.lf 15695193 28184456)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p5 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12201849 21792772) (.lf 15618367 28015715)) (.spT (.lf 12142444 21655783) (.lf 15542328 27848429))) (.spC (.spT (.lf 12083385 21519829) (.lf 15466732 27682355)) (.spT (.lf 11904310 21384170) (.lf 15391432 27516694)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p6 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11738343 21138085) (.lf 15331713 27366593)) (.spT (.lf 11669831 20995469) (.lf 15242229 27187624))) (.spC (.spT (.lf 11613137 20892410) (.lf 15168179 27054483)) (.spT (.lf 11567862 20753812) (.lf 15109044 26891861)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_14_p7 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11522694 20645335) (.lf 15050049 26759418)) (.spT (.lf 11466595 20309201) (.lf 14976777 26627528))) (.spC (.spT (.lf 11421891 20187917) (.lf 14918388 26481612)) (.spT (.lf 11377361 20096131) (.lf 14860227 26365289)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_14 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14384257 26436928) (.lf 17703701 32591731)) (.spT (.lf 14286310 26168851) (.lf 17583150 32281744))) (.spC (.spT (.lf 14168086 25860410) (.lf 17437645 31990832)) (.spT (.lf 13929432 25616652) (.lf 17310363 31702326)))) (.spC (.spC (.spT (.lf 13827882 25265607) (.lf 17184164 31441166)) (.spT (.lf 13600340 25040091) (.lf 17067094 31173578))) (.spC (.spT (.lf 13501111 24827432) (.lf 16942570 30916169)) (.spT (.lf 13415661 24495234) (.lf 16835339 30676960))))) (.spC (.spC (.spC (.spT (.lf 13319315 24289905) (.lf 16714435 30427237)) (.spT (.lf 13241500 24097911) (.lf 16616784 30199387))) (.spC (.spT (.lf 13151320 23784007) (.lf 16503618 29972864)) (.spT (.lf 13074412 23611089) (.lf 16407105 29763754)))) (.spC (.spC (.spT (.lf 12998298 23423875) (.lf 16311590 29540721)) (.spT (.lf 12808201 23120366) (.lf 16232176 29334246))) (.spC (.spT (.lf 12721142 22957806) (.lf 16121844 29129449)) (.spT (.lf 12646750 22789624) (.lf 16027564 28925176)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12579517 22622107) (.lf 15942358 28725041)) (.spT (.lf 12394271 22356983) (.lf 15864666 28554119))) (.spC (.spT (.lf 12333857 22201816) (.lf 15787337 28368744)) (.spT (.lf 12261869 22053522) (.lf 15695193 28184456)))) (.spC (.spC (.spT (.lf 12201849 21792772) (.lf 15618367 28015715)) (.spT (.lf 12142444 21655783) (.lf 15542328 27848429))) (.spC (.spT (.lf 12083385 21519829) (.lf 15466732 27682355)) (.spT (.lf 11904310 21384170) (.lf 15391432 27516694))))) (.spC (.spC (.spC (.spT (.lf 11738343 21138085) (.lf 15331713 27366593)) (.spT (.lf 11669831 20995469) (.lf 15242229 27187624))) (.spC (.spT (.lf 11613137 20892410) (.lf 15168179 27054483)) (.spT (.lf 11567862 20753812) (.lf 15109044 26891861)))) (.spC (.spC (.spT (.lf 11522694 20645335) (.lf 15050049 26759418)) (.spT (.lf 11466595 20309201) (.lf 14976777 26627528))) (.spC (.spT (.lf 11421891 20187917) (.lf 14918388 26481612)) (.spT (.lf 11377361 20096131) (.lf 14860227 26365289))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B7_sub_14_p0 c4_B7_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B7_sub_14_p2 c4_B7_sub_14_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B7_sub_14_p4 c4_B7_sub_14_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B7_sub_14_p6 c4_B7_sub_14_p7)))

private theorem c4_B7_sub_15_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 11276024 20032242) (.lf 14803395 26219599)) (.spT (.lf 11232062 19868910) (.lf 14745682 26089745))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 11130897 19778186) (.lf 14688194 25974768)) (.spT (.spC (.lf 11087501 19673500) (.lf 11087501 19673500)) (.lf 14630930 25845924))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p2 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 11049766 19459624) (.lf 11049766 19459624)) (.lf 14581134 25724955)) (.spT (.spC (.lf 11006687 19370358) (.spT (.lf 9230356 16263138) (.lf 10990564 19354234))) (.lf 14524287 25611262))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p3 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9203342 16167817) (.lf 10958398 19292673)) (.spT (.lf 9142627 16120366) (.lf 10936974 19239112))) (.lf 14474702 25490847)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p4 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9111439 16071495) (.lf 10899665 19179602)) (.spT (.lf 9093591 16024206) (.lf 10878314 19126225))) (.lf 14425325 25377984)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p5 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9068944 15966976) (.lf 10848830 19060588)) (.spT (.lf 9042400 15880855) (.lf 10817077 19007666))) (.lf 14376119 25272814)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p6 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9024780 15833144) (.lf 10795999 18953863)) (.spT (.lf 9002737 15782752) (.lf 10769629 18895848))) (.lf 14327077 25160720)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p7 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8983796 15741095) (.lf 10746970 18847641)) (.spT (.lf 8957502 15687278) (.lf 10715516 18784732))) (.lf 14278131 25062869)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p8 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8934261 15647607) (.lf 10687714 18737024)) (.spT (.lf 8916828 15601500) (.lf 10666860 18684889))) (.lf 14236383 24951539)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p9 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8895168 15552329) (.lf 10640948 18628228)) (.spT (.lf 8836309 15470089) (.lf 10620165 18581466))) (.lf 14187931 24854499)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p10 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8814768 15426389) (.lf 10594275 18530180)) (.spT (.lf 8793226 15340911) (.lf 10568385 18478400))) (.lf 14139508 24750735)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p11 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8768857 15291772) (.lf 10539096 18420567)) (.spT (.lf 8751764 15251647) (.lf 10518552 18374342))) (.lf 14098164 24647295)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_15_p12 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8690332 15206464) (.lf 10493986 18321866)) (.spT (.lf 8673458 15130847) (.lf 10473610 18281113))) (.lf 14056901 24551015)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_15 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 11276024 20032242) (.lf 14803395 26219599)) (.spT (.lf 11232062 19868910) (.lf 14745682 26089745))) (.spC (.spT (.lf 11130897 19778186) (.lf 14688194 25974768)) (.spT (.spC (.lf 11087501 19673500) (.lf 11087501 19673500)) (.lf 14630930 25845924)))) (.spC (.spC (.spT (.spC (.lf 11049766 19459624) (.lf 11049766 19459624)) (.lf 14581134 25724955)) (.spT (.spC (.lf 11006687 19370358) (.spT (.lf 9230356 16263138) (.lf 10990564 19354234))) (.lf 14524287 25611262))) (.spC (.spT (.spC (.spT (.lf 9203342 16167817) (.lf 10958398 19292673)) (.spT (.lf 9142627 16120366) (.lf 10936974 19239112))) (.lf 14474702 25490847)) (.spT (.spC (.spT (.lf 9111439 16071495) (.lf 10899665 19179602)) (.spT (.lf 9093591 16024206) (.lf 10878314 19126225))) (.lf 14425325 25377984))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9068944 15966976) (.lf 10848830 19060588)) (.spT (.lf 9042400 15880855) (.lf 10817077 19007666))) (.lf 14376119 25272814)) (.spT (.spC (.spT (.lf 9024780 15833144) (.lf 10795999 18953863)) (.spT (.lf 9002737 15782752) (.lf 10769629 18895848))) (.lf 14327077 25160720))) (.spC (.spT (.spC (.spT (.lf 8983796 15741095) (.lf 10746970 18847641)) (.spT (.lf 8957502 15687278) (.lf 10715516 18784732))) (.lf 14278131 25062869)) (.spT (.spC (.spT (.lf 8934261 15647607) (.lf 10687714 18737024)) (.spT (.lf 8916828 15601500) (.lf 10666860 18684889))) (.lf 14236383 24951539)))) (.spC (.spC (.spT (.spC (.spT (.lf 8895168 15552329) (.lf 10640948 18628228)) (.spT (.lf 8836309 15470089) (.lf 10620165 18581466))) (.lf 14187931 24854499)) (.spT (.spC (.spT (.lf 8814768 15426389) (.lf 10594275 18530180)) (.spT (.lf 8793226 15340911) (.lf 10568385 18478400))) (.lf 14139508 24750735))) (.spC (.spT (.spC (.spT (.lf 8768857 15291772) (.lf 10539096 18420567)) (.spT (.lf 8751764 15251647) (.lf 10518552 18374342))) (.lf 14098164 24647295)) (.spT (.spC (.spT (.lf 8690332 15206464) (.lf 10493986 18321866)) (.spT (.lf 8673458 15130847) (.lf 10473610 18281113))) (.lf 14056901 24551015)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p0 c4_B7_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p3 c4_B7_sub_15_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p5 c4_B7_sub_15_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p7 c4_B7_sub_15_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p9 c4_B7_sub_15_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B7_sub_15_p11 c4_B7_sub_15_p12))))

private theorem c4_B7_sub_16_p0 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8648661 15084560) (.lf 10443667 18225819)) (.spT (.lf 8631835 15039875) (.lf 10423348 18175023))) (.lf 14016714 24457478)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p1 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8614984 15002655) (.lf 10403000 18131683)) (.spT (.lf 8589819 14961148) (.lf 10372612 18081035))) (.lf 13975729 24375509)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p2 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8573034 14922721) (.lf 10352343 18036512)) (.spT (.lf 8556306 14878298) (.lf 10332143 17986013))) (.lf 13934811 24280024)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p3 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8499321 14797551) (.lf 10311973 17939481)) (.spT (.lf 8482721 14763407) (.lf 10291832 17899199))) (.lf 13894026 24184860)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p4 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8466193 14726604) (.lf 10271779 17856287)) (.spT (.lf 8445503 14684048) (.lf 10246677 17806083))) (.lf 13853399 24103486)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p5 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8429024 14646388) (.lf 10226683 17762330)) (.spT (.lf 8408375 14569075) (.lf 10201630 17717235))) (.lf 13826368 24022393)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p6 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8352260 14536032) (.lf 10181802 17678073)) (.spT (.lf 8335867 14492239) (.lf 10161818 17628113))) (.lf 13785953 23934825)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p7 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8321018 14460112) (.lf 10143717 17590400)) (.spT (.lf 8304845 14387218) (.lf 10124001 17550969))) (.lf 13745604 23847402)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p8 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8288793 14370108) (.lf 10104433 17508008)) (.spT (.lf 8272667 14327066) (.lf 10084775 17458862))) (.lf 13705690 23767545)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p9 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8256525 14275030) (.lf 10065097 17420373)) (.spT (.lf 8232383 14244987) (.lf 10035667 17381133))) (.lf 13678947 23687316)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p10 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8204707 14188475) (.lf 10025799 17341119)) (.spT (.lf 8169154 14135958) (.lf 10006237 17301994))) (.lf 13638833 23607166)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p11 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8145260 14094159) (.lf 9976969 17250935)) (.spT (.lf 8129320 14061288) (.lf 9957445 17211886))) (.lf 13612247 23534053)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p12 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8121551 14029364) (.lf 9947929 17176951)) (.spT (.lf 8101685 13998129) (.lf 9923595 17138016))) (.lf 13572625 23461249)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p13 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8089842 13964751) (.lf 9909089 17100049)) (.spT (.lf 8073980 13903123) (.lf 9889659 17070905))) (.lf 13546142 23381799)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p14 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8058272 13861692) (.lf 9870419 17023310)) (.spT (.lf 8042456 13829152) (.lf 9851046 16984565))) (.lf 13506521 23315746)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_16_p15 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8026748 13797543) (.lf 9831806 16946793)) (.spT (.lf 7972633 13765066) (.lf 9812471 16908123))) (.lf 13480141 23236607)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_16 :
    evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8648661 15084560) (.lf 10443667 18225819)) (.spT (.lf 8631835 15039875) (.lf 10423348 18175023))) (.lf 14016714 24457478)) (.spT (.spC (.spT (.lf 8614984 15002655) (.lf 10403000 18131683)) (.spT (.lf 8589819 14961148) (.lf 10372612 18081035))) (.lf 13975729 24375509))) (.spC (.spT (.spC (.spT (.lf 8573034 14922721) (.lf 10352343 18036512)) (.spT (.lf 8556306 14878298) (.lf 10332143 17986013))) (.lf 13934811 24280024)) (.spT (.spC (.spT (.lf 8499321 14797551) (.lf 10311973 17939481)) (.spT (.lf 8482721 14763407) (.lf 10291832 17899199))) (.lf 13894026 24184860)))) (.spC (.spC (.spT (.spC (.spT (.lf 8466193 14726604) (.lf 10271779 17856287)) (.spT (.lf 8445503 14684048) (.lf 10246677 17806083))) (.lf 13853399 24103486)) (.spT (.spC (.spT (.lf 8429024 14646388) (.lf 10226683 17762330)) (.spT (.lf 8408375 14569075) (.lf 10201630 17717235))) (.lf 13826368 24022393))) (.spC (.spT (.spC (.spT (.lf 8352260 14536032) (.lf 10181802 17678073)) (.spT (.lf 8335867 14492239) (.lf 10161818 17628113))) (.lf 13785953 23934825)) (.spT (.spC (.spT (.lf 8321018 14460112) (.lf 10143717 17590400)) (.spT (.lf 8304845 14387218) (.lf 10124001 17550969))) (.lf 13745604 23847402))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8288793 14370108) (.lf 10104433 17508008)) (.spT (.lf 8272667 14327066) (.lf 10084775 17458862))) (.lf 13705690 23767545)) (.spT (.spC (.spT (.lf 8256525 14275030) (.lf 10065097 17420373)) (.spT (.lf 8232383 14244987) (.lf 10035667 17381133))) (.lf 13678947 23687316))) (.spC (.spT (.spC (.spT (.lf 8204707 14188475) (.lf 10025799 17341119)) (.spT (.lf 8169154 14135958) (.lf 10006237 17301994))) (.lf 13638833 23607166)) (.spT (.spC (.spT (.lf 8145260 14094159) (.lf 9976969 17250935)) (.spT (.lf 8129320 14061288) (.lf 9957445 17211886))) (.lf 13612247 23534053)))) (.spC (.spC (.spT (.spC (.spT (.lf 8121551 14029364) (.lf 9947929 17176951)) (.spT (.lf 8101685 13998129) (.lf 9923595 17138016))) (.lf 13572625 23461249)) (.spT (.spC (.spT (.lf 8089842 13964751) (.lf 9909089 17100049)) (.spT (.lf 8073980 13903123) (.lf 9889659 17070905))) (.lf 13546142 23381799))) (.spC (.spT (.spC (.spT (.lf 8058272 13861692) (.lf 9870419 17023310)) (.spT (.lf 8042456 13829152) (.lf 9851046 16984565))) (.lf 13506521 23315746)) (.spT (.spC (.spT (.lf 8026748 13797543) (.lf 9831806 16946793)) (.spT (.lf 7972633 13765066) (.lf 9812471 16908123))) (.lf 13480141 23236607)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p0 c4_B7_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p2 c4_B7_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p4 c4_B7_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p6 c4_B7_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p8 c4_B7_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p10 c4_B7_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p12 c4_B7_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B7_sub_16_p14 c4_B7_sub_16_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14384257 26436928) (.lf 17703701 32591731)) (.spT (.lf 14286310 26168851) (.lf 17583150 32281744))) (.spC (.spT (.lf 14168086 25860410) (.lf 17437645 31990832)) (.spT (.lf 13929432 25616652) (.lf 17310363 31702326)))) (.spC (.spC (.spT (.lf 13827882 25265607) (.lf 17184164 31441166)) (.spT (.lf 13600340 25040091) (.lf 17067094 31173578))) (.spC (.spT (.lf 13501111 24827432) (.lf 16942570 30916169)) (.spT (.lf 13415661 24495234) (.lf 16835339 30676960))))) (.spC (.spC (.spC (.spT (.lf 13319315 24289905) (.lf 16714435 30427237)) (.spT (.lf 13241500 24097911) (.lf 16616784 30199387))) (.spC (.spT (.lf 13151320 23784007) (.lf 16503618 29972864)) (.spT (.lf 13074412 23611089) (.lf 16407105 29763754)))) (.spC (.spC (.spT (.lf 12998298 23423875) (.lf 16311590 29540721)) (.spT (.lf 12808201 23120366) (.lf 16232176 29334246))) (.spC (.spT (.lf 12721142 22957806) (.lf 16121844 29129449)) (.spT (.lf 12646750 22789624) (.lf 16027564 28925176)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12579517 22622107) (.lf 15942358 28725041)) (.spT (.lf 12394271 22356983) (.lf 15864666 28554119))) (.spC (.spT (.lf 12333857 22201816) (.lf 15787337 28368744)) (.spT (.lf 12261869 22053522) (.lf 15695193 28184456)))) (.spC (.spC (.spT (.lf 12201849 21792772) (.lf 15618367 28015715)) (.spT (.lf 12142444 21655783) (.lf 15542328 27848429))) (.spC (.spT (.lf 12083385 21519829) (.lf 15466732 27682355)) (.spT (.lf 11904310 21384170) (.lf 15391432 27516694))))) (.spC (.spC (.spC (.spT (.lf 11738343 21138085) (.lf 15331713 27366593)) (.spT (.lf 11669831 20995469) (.lf 15242229 27187624))) (.spC (.spT (.lf 11613137 20892410) (.lf 15168179 27054483)) (.spT (.lf 11567862 20753812) (.lf 15109044 26891861)))) (.spC (.spC (.spT (.lf 11522694 20645335) (.lf 15050049 26759418)) (.spT (.lf 11466595 20309201) (.lf 14976777 26627528))) (.spC (.spT (.lf 11421891 20187917) (.lf 14918388 26481612)) (.spT (.lf 11377361 20096131) (.lf 14860227 26365289))))))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 11276024 20032242) (.lf 14803395 26219599)) (.spT (.lf 11232062 19868910) (.lf 14745682 26089745))) (.spC (.spT (.lf 11130897 19778186) (.lf 14688194 25974768)) (.spT (.spC (.lf 11087501 19673500) (.lf 11087501 19673500)) (.lf 14630930 25845924)))) (.spC (.spC (.spT (.spC (.lf 11049766 19459624) (.lf 11049766 19459624)) (.lf 14581134 25724955)) (.spT (.spC (.lf 11006687 19370358) (.spT (.lf 9230356 16263138) (.lf 10990564 19354234))) (.lf 14524287 25611262))) (.spC (.spT (.spC (.spT (.lf 9203342 16167817) (.lf 10958398 19292673)) (.spT (.lf 9142627 16120366) (.lf 10936974 19239112))) (.lf 14474702 25490847)) (.spT (.spC (.spT (.lf 9111439 16071495) (.lf 10899665 19179602)) (.spT (.lf 9093591 16024206) (.lf 10878314 19126225))) (.lf 14425325 25377984))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9068944 15966976) (.lf 10848830 19060588)) (.spT (.lf 9042400 15880855) (.lf 10817077 19007666))) (.lf 14376119 25272814)) (.spT (.spC (.spT (.lf 9024780 15833144) (.lf 10795999 18953863)) (.spT (.lf 9002737 15782752) (.lf 10769629 18895848))) (.lf 14327077 25160720))) (.spC (.spT (.spC (.spT (.lf 8983796 15741095) (.lf 10746970 18847641)) (.spT (.lf 8957502 15687278) (.lf 10715516 18784732))) (.lf 14278131 25062869)) (.spT (.spC (.spT (.lf 8934261 15647607) (.lf 10687714 18737024)) (.spT (.lf 8916828 15601500) (.lf 10666860 18684889))) (.lf 14236383 24951539)))) (.spC (.spC (.spT (.spC (.spT (.lf 8895168 15552329) (.lf 10640948 18628228)) (.spT (.lf 8836309 15470089) (.lf 10620165 18581466))) (.lf 14187931 24854499)) (.spT (.spC (.spT (.lf 8814768 15426389) (.lf 10594275 18530180)) (.spT (.lf 8793226 15340911) (.lf 10568385 18478400))) (.lf 14139508 24750735))) (.spC (.spT (.spC (.spT (.lf 8768857 15291772) (.lf 10539096 18420567)) (.spT (.lf 8751764 15251647) (.lf 10518552 18374342))) (.lf 14098164 24647295)) (.spT (.spC (.spT (.lf 8690332 15206464) (.lf 10493986 18321866)) (.spT (.lf 8673458 15130847) (.lf 10473610 18281113))) (.lf 14056901 24551015)))))) = true) ∧
    (evalC4Tree fn4_B7_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8648661 15084560) (.lf 10443667 18225819)) (.spT (.lf 8631835 15039875) (.lf 10423348 18175023))) (.lf 14016714 24457478)) (.spT (.spC (.spT (.lf 8614984 15002655) (.lf 10403000 18131683)) (.spT (.lf 8589819 14961148) (.lf 10372612 18081035))) (.lf 13975729 24375509))) (.spC (.spT (.spC (.spT (.lf 8573034 14922721) (.lf 10352343 18036512)) (.spT (.lf 8556306 14878298) (.lf 10332143 17986013))) (.lf 13934811 24280024)) (.spT (.spC (.spT (.lf 8499321 14797551) (.lf 10311973 17939481)) (.spT (.lf 8482721 14763407) (.lf 10291832 17899199))) (.lf 13894026 24184860)))) (.spC (.spC (.spT (.spC (.spT (.lf 8466193 14726604) (.lf 10271779 17856287)) (.spT (.lf 8445503 14684048) (.lf 10246677 17806083))) (.lf 13853399 24103486)) (.spT (.spC (.spT (.lf 8429024 14646388) (.lf 10226683 17762330)) (.spT (.lf 8408375 14569075) (.lf 10201630 17717235))) (.lf 13826368 24022393))) (.spC (.spT (.spC (.spT (.lf 8352260 14536032) (.lf 10181802 17678073)) (.spT (.lf 8335867 14492239) (.lf 10161818 17628113))) (.lf 13785953 23934825)) (.spT (.spC (.spT (.lf 8321018 14460112) (.lf 10143717 17590400)) (.spT (.lf 8304845 14387218) (.lf 10124001 17550969))) (.lf 13745604 23847402))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8288793 14370108) (.lf 10104433 17508008)) (.spT (.lf 8272667 14327066) (.lf 10084775 17458862))) (.lf 13705690 23767545)) (.spT (.spC (.spT (.lf 8256525 14275030) (.lf 10065097 17420373)) (.spT (.lf 8232383 14244987) (.lf 10035667 17381133))) (.lf 13678947 23687316))) (.spC (.spT (.spC (.spT (.lf 8204707 14188475) (.lf 10025799 17341119)) (.spT (.lf 8169154 14135958) (.lf 10006237 17301994))) (.lf 13638833 23607166)) (.spT (.spC (.spT (.lf 8145260 14094159) (.lf 9976969 17250935)) (.spT (.lf 8129320 14061288) (.lf 9957445 17211886))) (.lf 13612247 23534053)))) (.spC (.spC (.spT (.spC (.spT (.lf 8121551 14029364) (.lf 9947929 17176951)) (.spT (.lf 8101685 13998129) (.lf 9923595 17138016))) (.lf 13572625 23461249)) (.spT (.spC (.spT (.lf 8089842 13964751) (.lf 9909089 17100049)) (.spT (.lf 8073980 13903123) (.lf 9889659 17070905))) (.lf 13546142 23381799))) (.spC (.spT (.spC (.spT (.lf 8058272 13861692) (.lf 9870419 17023310)) (.spT (.lf 8042456 13829152) (.lf 9851046 16984565))) (.lf 13506521 23315746)) (.spT (.spC (.spT (.lf 8026748 13797543) (.lf 9831806 16946793)) (.spT (.lf 7972633 13765066) (.lf 9812471 16908123))) (.lf 13480141 23236607)))))) = true) :=
  ⟨c4_B7_sub_14, c4_B7_sub_15, c4_B7_sub_16⟩
