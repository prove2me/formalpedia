-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:41.53433+00:00
-- url     : https://prove2.me/submissions/5ec4e1cd-a7d7-4da5-9f8f-a52802936f7e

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

private theorem c4_B0b_sub_28_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34653783 34653783) (.lf 38345572 39278533)) (.spT (.lf 34480453 34480453) (.lf 38158884 39110514))) (.spC (.spT (.lf 34313097 34313097) (.lf 38010116 38943222)) (.spT (.lf 34151437 34151437) (.lf 37861928 38795035)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33995213 33995213) (.lf 37714308 38629107)) (.spT (.lf 33844179 33844179) (.lf 37567274 38482072))) (.spC (.spT (.lf 33698104 33698104) (.lf 37420910 38335709)) (.spT (.lf 33556771 33556771) (.lf 37293193 38207992)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33419975 33419975) (.lf 37165667 38062512)) (.spT (.lf 33287522 33287522) (.lf 37038822 37935666))) (.spC (.spT (.lf 33159229 33159229) (.lf 36912470 37809253)) (.spT (.lf 33034924 33034924) (.lf 36804487 37683272)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32914443 32914443) (.lf 36679149 37575905)) (.spT (.lf 32797631 32797631) (.lf 36571795 37450659))) (.spC (.spT (.lf 32684343 32684343) (.lf 36482673 37343645)) (.spT (.lf 32574439 32574439) (.lf 36375999 37236971)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32467787 32467787) (.lf 36277736 37123247)) (.spT (.lf 32364263 32364263) (.lf 36171660 37017172))) (.spC (.spT (.lf 32263748 32263748) (.lf 36065757 36928948)) (.spT (.lf 32166128 32166128) (.lf 35995385 36823390)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32071296 32071296) (.lf 35907332 36735165)) (.spT (.lf 31979151 31979151) (.lf 35819796 36647629))) (.spC (.spT (.lf 31889594 31889594) (.lf 35732345 36560178)) (.spT (.lf 31802534 31802534) (.lf 35662657 36490490)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31717881 31717881) (.lf 35577292 36405092)) (.spT (.lf 31635552 31635552) (.lf 35507873 36335673))) (.spC (.spT (.lf 31555465 31555465) (.lf 35421302 36231747)) (.spT (.lf 31477544 31477544) (.lf 35369441 36162598)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_28_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31401716 31401716) (.lf 35283492 36093836)) (.spT (.lf 31327911 31327911) (.lf 35214646 36024990))) (.spC (.spT (.lf 31256060 31256060) (.lf 35163070 35956228)) (.spT (.lf 31186100 31186100) (.lf 35094460 35887617)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_28 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34653783 34653783) (.lf 38345572 39278533)) (.spT (.lf 34480453 34480453) (.lf 38158884 39110514))) (.spC (.spT (.lf 34313097 34313097) (.lf 38010116 38943222)) (.spT (.lf 34151437 34151437) (.lf 37861928 38795035)))) (.spC (.spC (.spT (.lf 33995213 33995213) (.lf 37714308 38629107)) (.spT (.lf 33844179 33844179) (.lf 37567274 38482072))) (.spC (.spT (.lf 33698104 33698104) (.lf 37420910 38335709)) (.spT (.lf 33556771 33556771) (.lf 37293193 38207992))))) (.spC (.spC (.spC (.spT (.lf 33419975 33419975) (.lf 37165667 38062512)) (.spT (.lf 33287522 33287522) (.lf 37038822 37935666))) (.spC (.spT (.lf 33159229 33159229) (.lf 36912470 37809253)) (.spT (.lf 33034924 33034924) (.lf 36804487 37683272)))) (.spC (.spC (.spT (.lf 32914443 32914443) (.lf 36679149 37575905)) (.spT (.lf 32797631 32797631) (.lf 36571795 37450659))) (.spC (.spT (.lf 32684343 32684343) (.lf 36482673 37343645)) (.spT (.lf 32574439 32574439) (.lf 36375999 37236971)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32467787 32467787) (.lf 36277736 37123247)) (.spT (.lf 32364263 32364263) (.lf 36171660 37017172))) (.spC (.spT (.lf 32263748 32263748) (.lf 36065757 36928948)) (.spT (.lf 32166128 32166128) (.lf 35995385 36823390)))) (.spC (.spC (.spT (.lf 32071296 32071296) (.lf 35907332 36735165)) (.spT (.lf 31979151 31979151) (.lf 35819796 36647629))) (.spC (.spT (.lf 31889594 31889594) (.lf 35732345 36560178)) (.spT (.lf 31802534 31802534) (.lf 35662657 36490490))))) (.spC (.spC (.spC (.spT (.lf 31717881 31717881) (.lf 35577292 36405092)) (.spT (.lf 31635552 31635552) (.lf 35507873 36335673))) (.spC (.spT (.lf 31555465 31555465) (.lf 35421302 36231747)) (.spT (.lf 31477544 31477544) (.lf 35369441 36162598)))) (.spC (.spC (.spT (.lf 31401716 31401716) (.lf 35283492 36093836)) (.spT (.lf 31327911 31327911) (.lf 35214646 36024990))) (.spC (.spT (.lf 31256060 31256060) (.lf 35163070 35956228)) (.spT (.lf 31186100 31186100) (.lf 35094460 35887617))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B0b_sub_28_p0 c4_B0b_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B0b_sub_28_p2 c4_B0b_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B0b_sub_28_p4 c4_B0b_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B0b_sub_28_p6 c4_B0b_sub_28_p7)))

private theorem c4_B0b_sub_29_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31117970 31117970) (.lf 35026165 35821794)) (.spT (.lf 31051611 31051611) (.lf 34974908 35753451))) (.spC (.spT (.lf 30986966 30986966) (.lf 34906664 35685232)) (.spT (.lf 30923980 30923980) (.lf 34855556 35634124)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30862603 30862603) (.lf 34804622 35583240)) (.spT (.lf 30802785 30802785) (.lf 34736710 35515328))) (.spC (.spT (.lf 30744477 30744477) (.lf 34685926 35464527)) (.spT (.lf 30687634 30687634) (.lf 34635141 35413742)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30632211 30632211) (.lf 34600786 35362492)) (.spT (.lf 30578168 30578168) (.lf 34550151 35311856))) (.spC (.spT (.lf 30525461 30525461) (.lf 34499515 35261221)) (.spT (.lf 30474054 30474054) (.lf 34449028 35210734)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30423907 30423907) (.lf 34398738 35160378)) (.spT (.lf 30374985 30374985) (.lf 34365178 35110038))) (.spC (.spT (.lf 30327253 30327253) (.lf 34314806 35076413)) (.spT (.lf 30280677 30280677) (.lf 34281311 35026172)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30235225 30235225) (.lf 34232689 34977124)) (.spT (.lf 30190865 30190865) (.lf 34199275 34943709))) (.spC (.spT (.lf 30147568 30147568) (.lf 34165894 34910312)) (.spT (.lf 30105305 30105305) (.lf 34132545 34860288)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30064047 30064047) (.lf 34082619 34827021)) (.spT (.lf 30023768 30023768) (.lf 34049351 34793753))) (.spC (.spT (.lf 29984441 29984441) (.lf 34016116 34743901)) (.spT (.lf 29946041 29946041) (.lf 33982914 34710698)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29908545 29908545) (.lf 33949832 34677624)) (.spT (.lf 29871928 29871928) (.lf 33916694 34644486))) (.spC (.spT (.lf 29836168 29836168) (.lf 33883604 34611388)) (.spT (.lf 29801243 29801243) (.lf 33867059 34578299)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_29_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29767132 29767132) (.lf 33834002 34545258)) (.spT (.lf 29733814 29733814) (.lf 33800977 34528745))) (.spC (.spT (.lf 29701269 29701269) (.lf 33784465 34495729)) (.spT (.lf 29669479 29669479) (.lf 33751488 34462752)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_29 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31117970 31117970) (.lf 35026165 35821794)) (.spT (.lf 31051611 31051611) (.lf 34974908 35753451))) (.spC (.spT (.lf 30986966 30986966) (.lf 34906664 35685232)) (.spT (.lf 30923980 30923980) (.lf 34855556 35634124)))) (.spC (.spC (.spT (.lf 30862603 30862603) (.lf 34804622 35583240)) (.spT (.lf 30802785 30802785) (.lf 34736710 35515328))) (.spC (.spT (.lf 30744477 30744477) (.lf 34685926 35464527)) (.spT (.lf 30687634 30687634) (.lf 34635141 35413742))))) (.spC (.spC (.spC (.spT (.lf 30632211 30632211) (.lf 34600786 35362492)) (.spT (.lf 30578168 30578168) (.lf 34550151 35311856))) (.spC (.spT (.lf 30525461 30525461) (.lf 34499515 35261221)) (.spT (.lf 30474054 30474054) (.lf 34449028 35210734)))) (.spC (.spC (.spT (.lf 30423907 30423907) (.lf 34398738 35160378)) (.spT (.lf 30374985 30374985) (.lf 34365178 35110038))) (.spC (.spT (.lf 30327253 30327253) (.lf 34314806 35076413)) (.spT (.lf 30280677 30280677) (.lf 34281311 35026172)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30235225 30235225) (.lf 34232689 34977124)) (.spT (.lf 30190865 30190865) (.lf 34199275 34943709))) (.spC (.spT (.lf 30147568 30147568) (.lf 34165894 34910312)) (.spT (.lf 30105305 30105305) (.lf 34132545 34860288)))) (.spC (.spC (.spT (.lf 30064047 30064047) (.lf 34082619 34827021)) (.spT (.lf 30023768 30023768) (.lf 34049351 34793753))) (.spC (.spT (.lf 29984441 29984441) (.lf 34016116 34743901)) (.spT (.lf 29946041 29946041) (.lf 33982914 34710698))))) (.spC (.spC (.spC (.spT (.lf 29908545 29908545) (.lf 33949832 34677624)) (.spT (.lf 29871928 29871928) (.lf 33916694 34644486))) (.spC (.spT (.lf 29836168 29836168) (.lf 33883604 34611388)) (.spT (.lf 29801243 29801243) (.lf 33867059 34578299)))) (.spC (.spC (.spT (.lf 29767132 29767132) (.lf 33834002 34545258)) (.spT (.lf 29733814 29733814) (.lf 33800977 34528745))) (.spC (.spT (.lf 29701269 29701269) (.lf 33784465 34495729)) (.spT (.lf 29669479 29669479) (.lf 33751488 34462752))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B0b_sub_29_p0 c4_B0b_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B0b_sub_29_p2 c4_B0b_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B0b_sub_29_p4 c4_B0b_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B0b_sub_29_p6 c4_B0b_sub_29_p7)))

private theorem c4_B0b_sub_30_p0 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55344064 55344064) (.lf 62666913 64672603)) (.spT (.lf 55057593 55057593) (.lf 62422598 64367209))) (.spC (.spT (.lf 54793350 54793350) (.lf 62179233 64124082)) (.spT (.lf 54549325 54549325) (.lf 61967121 63911969)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p1 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54323739 54323739) (.lf 61755590 63669930)) (.spT (.lf 54115013 54115013) (.lf 61575018 63489358))) (.spC (.spT (.lf 53921736 53921736) (.lf 61424689 63309050)) (.spT (.lf 53742650 53742650) (.lf 61274945 63159307)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p2 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53576624 53576624) (.lf 61099299 62982200)) (.spT (.lf 53422644 53422644) (.lf 60980081 62833177))) (.spC (.spT (.lf 53279793 53279793) (.lf 60890870 62714278)) (.spT (.lf 53147243 53147243) (.lf 60772059 62595467)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p3 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53024245 53024245) (.lf 60683138 62476771)) (.spT (.lf 52910116 52910116) (.lf 60594333 62387966))) (.spC (.spT (.lf 52804238 52804238) (.lf 60505601 62269690)) (.spT (.lf 52706045 52706045) (.lf 60417013 62181102)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p4 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52615020 52615020) (.lf 60364530 62129137)) (.spT (.lf 52530691 52530691) (.lf 60305609 62040755))) (.spC (.spT (.lf 52452624 52452624) (.lf 60246745 61981921)) (.spT (.lf 52380421 52380421) (.lf 60187939 61923115)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p5 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52313714 52313714) (.lf 60129305 61864466)) (.spT (.lf 52252167 52252167) (.lf 69654222 69654222))) (.spC (.spT (.lf 52195467 52195467) (.lf 69632404 69632404)) (.spT (.lf 52143325 52143325) (.lf 69614927 69614927)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p6 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52095475 52095475) (.lf 69601528 69601528)) (.spT (.lf 52051670 52051670) (.lf 69591959 69591959))) (.spC (.spT (.lf 52011680 52011680) (.lf 69585995 69585995)) (.spT (.lf 51975291 51975291) (.lf 69583422 69583422)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_30_p7 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51942305 51942305) (.lf 69584046 69584046)) (.spT (.lf 51912536 51912536) (.lf 69587683 69587683))) (.spC (.spT (.lf 51885813 51885813) (.lf 69594163 69594163)) (.spT (.lf 51263293 52442473) (.lf 69603327 69603327)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_30 :
    evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55344064 55344064) (.lf 62666913 64672603)) (.spT (.lf 55057593 55057593) (.lf 62422598 64367209))) (.spC (.spT (.lf 54793350 54793350) (.lf 62179233 64124082)) (.spT (.lf 54549325 54549325) (.lf 61967121 63911969)))) (.spC (.spC (.spT (.lf 54323739 54323739) (.lf 61755590 63669930)) (.spT (.lf 54115013 54115013) (.lf 61575018 63489358))) (.spC (.spT (.lf 53921736 53921736) (.lf 61424689 63309050)) (.spT (.lf 53742650 53742650) (.lf 61274945 63159307))))) (.spC (.spC (.spC (.spT (.lf 53576624 53576624) (.lf 61099299 62982200)) (.spT (.lf 53422644 53422644) (.lf 60980081 62833177))) (.spC (.spT (.lf 53279793 53279793) (.lf 60890870 62714278)) (.spT (.lf 53147243 53147243) (.lf 60772059 62595467)))) (.spC (.spC (.spT (.lf 53024245 53024245) (.lf 60683138 62476771)) (.spT (.lf 52910116 52910116) (.lf 60594333 62387966))) (.spC (.spT (.lf 52804238 52804238) (.lf 60505601 62269690)) (.spT (.lf 52706045 52706045) (.lf 60417013 62181102)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52615020 52615020) (.lf 60364530 62129137)) (.spT (.lf 52530691 52530691) (.lf 60305609 62040755))) (.spC (.spT (.lf 52452624 52452624) (.lf 60246745 61981921)) (.spT (.lf 52380421 52380421) (.lf 60187939 61923115)))) (.spC (.spC (.spT (.lf 52313714 52313714) (.lf 60129305 61864466)) (.spT (.lf 52252167 52252167) (.lf 69654222 69654222))) (.spC (.spT (.lf 52195467 52195467) (.lf 69632404 69632404)) (.spT (.lf 52143325 52143325) (.lf 69614927 69614927))))) (.spC (.spC (.spC (.spT (.lf 52095475 52095475) (.lf 69601528 69601528)) (.spT (.lf 52051670 52051670) (.lf 69591959 69591959))) (.spC (.spT (.lf 52011680 52011680) (.lf 69585995 69585995)) (.spT (.lf 51975291 51975291) (.lf 69583422 69583422)))) (.spC (.spC (.spT (.lf 51942305 51942305) (.lf 69584046 69584046)) (.spT (.lf 51912536 51912536) (.lf 69587683 69587683))) (.spC (.spT (.lf 51885813 51885813) (.lf 69594163 69594163)) (.spT (.lf 51263293 52442473) (.lf 69603327 69603327))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0b_sub_30_p0 c4_B0b_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0b_sub_30_p2 c4_B0b_sub_30_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0b_sub_30_p4 c4_B0b_sub_30_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0b_sub_30_p6 c4_B0b_sub_30_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34653783 34653783) (.lf 38345572 39278533)) (.spT (.lf 34480453 34480453) (.lf 38158884 39110514))) (.spC (.spT (.lf 34313097 34313097) (.lf 38010116 38943222)) (.spT (.lf 34151437 34151437) (.lf 37861928 38795035)))) (.spC (.spC (.spT (.lf 33995213 33995213) (.lf 37714308 38629107)) (.spT (.lf 33844179 33844179) (.lf 37567274 38482072))) (.spC (.spT (.lf 33698104 33698104) (.lf 37420910 38335709)) (.spT (.lf 33556771 33556771) (.lf 37293193 38207992))))) (.spC (.spC (.spC (.spT (.lf 33419975 33419975) (.lf 37165667 38062512)) (.spT (.lf 33287522 33287522) (.lf 37038822 37935666))) (.spC (.spT (.lf 33159229 33159229) (.lf 36912470 37809253)) (.spT (.lf 33034924 33034924) (.lf 36804487 37683272)))) (.spC (.spC (.spT (.lf 32914443 32914443) (.lf 36679149 37575905)) (.spT (.lf 32797631 32797631) (.lf 36571795 37450659))) (.spC (.spT (.lf 32684343 32684343) (.lf 36482673 37343645)) (.spT (.lf 32574439 32574439) (.lf 36375999 37236971)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32467787 32467787) (.lf 36277736 37123247)) (.spT (.lf 32364263 32364263) (.lf 36171660 37017172))) (.spC (.spT (.lf 32263748 32263748) (.lf 36065757 36928948)) (.spT (.lf 32166128 32166128) (.lf 35995385 36823390)))) (.spC (.spC (.spT (.lf 32071296 32071296) (.lf 35907332 36735165)) (.spT (.lf 31979151 31979151) (.lf 35819796 36647629))) (.spC (.spT (.lf 31889594 31889594) (.lf 35732345 36560178)) (.spT (.lf 31802534 31802534) (.lf 35662657 36490490))))) (.spC (.spC (.spC (.spT (.lf 31717881 31717881) (.lf 35577292 36405092)) (.spT (.lf 31635552 31635552) (.lf 35507873 36335673))) (.spC (.spT (.lf 31555465 31555465) (.lf 35421302 36231747)) (.spT (.lf 31477544 31477544) (.lf 35369441 36162598)))) (.spC (.spC (.spT (.lf 31401716 31401716) (.lf 35283492 36093836)) (.spT (.lf 31327911 31327911) (.lf 35214646 36024990))) (.spC (.spT (.lf 31256060 31256060) (.lf 35163070 35956228)) (.spT (.lf 31186100 31186100) (.lf 35094460 35887617))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31117970 31117970) (.lf 35026165 35821794)) (.spT (.lf 31051611 31051611) (.lf 34974908 35753451))) (.spC (.spT (.lf 30986966 30986966) (.lf 34906664 35685232)) (.spT (.lf 30923980 30923980) (.lf 34855556 35634124)))) (.spC (.spC (.spT (.lf 30862603 30862603) (.lf 34804622 35583240)) (.spT (.lf 30802785 30802785) (.lf 34736710 35515328))) (.spC (.spT (.lf 30744477 30744477) (.lf 34685926 35464527)) (.spT (.lf 30687634 30687634) (.lf 34635141 35413742))))) (.spC (.spC (.spC (.spT (.lf 30632211 30632211) (.lf 34600786 35362492)) (.spT (.lf 30578168 30578168) (.lf 34550151 35311856))) (.spC (.spT (.lf 30525461 30525461) (.lf 34499515 35261221)) (.spT (.lf 30474054 30474054) (.lf 34449028 35210734)))) (.spC (.spC (.spT (.lf 30423907 30423907) (.lf 34398738 35160378)) (.spT (.lf 30374985 30374985) (.lf 34365178 35110038))) (.spC (.spT (.lf 30327253 30327253) (.lf 34314806 35076413)) (.spT (.lf 30280677 30280677) (.lf 34281311 35026172)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30235225 30235225) (.lf 34232689 34977124)) (.spT (.lf 30190865 30190865) (.lf 34199275 34943709))) (.spC (.spT (.lf 30147568 30147568) (.lf 34165894 34910312)) (.spT (.lf 30105305 30105305) (.lf 34132545 34860288)))) (.spC (.spC (.spT (.lf 30064047 30064047) (.lf 34082619 34827021)) (.spT (.lf 30023768 30023768) (.lf 34049351 34793753))) (.spC (.spT (.lf 29984441 29984441) (.lf 34016116 34743901)) (.spT (.lf 29946041 29946041) (.lf 33982914 34710698))))) (.spC (.spC (.spC (.spT (.lf 29908545 29908545) (.lf 33949832 34677624)) (.spT (.lf 29871928 29871928) (.lf 33916694 34644486))) (.spC (.spT (.lf 29836168 29836168) (.lf 33883604 34611388)) (.spT (.lf 29801243 29801243) (.lf 33867059 34578299)))) (.spC (.spC (.spT (.lf 29767132 29767132) (.lf 33834002 34545258)) (.spT (.lf 29733814 29733814) (.lf 33800977 34528745))) (.spC (.spT (.lf 29701269 29701269) (.lf 33784465 34495729)) (.spT (.lf 29669479 29669479) (.lf 33751488 34462752))))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55344064 55344064) (.lf 62666913 64672603)) (.spT (.lf 55057593 55057593) (.lf 62422598 64367209))) (.spC (.spT (.lf 54793350 54793350) (.lf 62179233 64124082)) (.spT (.lf 54549325 54549325) (.lf 61967121 63911969)))) (.spC (.spC (.spT (.lf 54323739 54323739) (.lf 61755590 63669930)) (.spT (.lf 54115013 54115013) (.lf 61575018 63489358))) (.spC (.spT (.lf 53921736 53921736) (.lf 61424689 63309050)) (.spT (.lf 53742650 53742650) (.lf 61274945 63159307))))) (.spC (.spC (.spC (.spT (.lf 53576624 53576624) (.lf 61099299 62982200)) (.spT (.lf 53422644 53422644) (.lf 60980081 62833177))) (.spC (.spT (.lf 53279793 53279793) (.lf 60890870 62714278)) (.spT (.lf 53147243 53147243) (.lf 60772059 62595467)))) (.spC (.spC (.spT (.lf 53024245 53024245) (.lf 60683138 62476771)) (.spT (.lf 52910116 52910116) (.lf 60594333 62387966))) (.spC (.spT (.lf 52804238 52804238) (.lf 60505601 62269690)) (.spT (.lf 52706045 52706045) (.lf 60417013 62181102)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52615020 52615020) (.lf 60364530 62129137)) (.spT (.lf 52530691 52530691) (.lf 60305609 62040755))) (.spC (.spT (.lf 52452624 52452624) (.lf 60246745 61981921)) (.spT (.lf 52380421 52380421) (.lf 60187939 61923115)))) (.spC (.spC (.spT (.lf 52313714 52313714) (.lf 60129305 61864466)) (.spT (.lf 52252167 52252167) (.lf 69654222 69654222))) (.spC (.spT (.lf 52195467 52195467) (.lf 69632404 69632404)) (.spT (.lf 52143325 52143325) (.lf 69614927 69614927))))) (.spC (.spC (.spC (.spT (.lf 52095475 52095475) (.lf 69601528 69601528)) (.spT (.lf 52051670 52051670) (.lf 69591959 69591959))) (.spC (.spT (.lf 52011680 52011680) (.lf 69585995 69585995)) (.spT (.lf 51975291 51975291) (.lf 69583422 69583422)))) (.spC (.spC (.spT (.lf 51942305 51942305) (.lf 69584046 69584046)) (.spT (.lf 51912536 51912536) (.lf 69587683 69587683))) (.spC (.spT (.lf 51885813 51885813) (.lf 69594163 69594163)) (.spT (.lf 51263293 52442473) (.lf 69603327 69603327))))))) = true) :=
  ⟨c4_B0b_sub_28, c4_B0b_sub_29, c4_B0b_sub_30⟩
