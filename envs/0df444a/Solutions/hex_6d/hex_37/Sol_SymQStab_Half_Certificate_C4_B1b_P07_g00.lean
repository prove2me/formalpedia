-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:49.005898+00:00
-- url     : https://prove2.me/submissions/bec6cdec-050f-4d49-9faf-c472bfccc5bd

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

private theorem c4_B1b_sub_126_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40160276 40160276) (.lf 43770049 46520601)) (.spT (.lf 40132826 40132826) (.lf 43748677 46477857))) (.spT (.lf 40092962 40092962) (.lf 43727347 46435175))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 40042207 40042207) (.lf 43684686 46371226)) (.spT (.lf 39994127 39994127) (.lf 43663355 46328565))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39948652 39948652) (.lf 43642035 46285966)) (.spT (.lf 39905718 39905718) (.lf 43620736 46222069))) (.spC (.spT (.lf 39865259 39865259) (.lf 43599447 46179502)) (.spT (.lf 39827216 39827216) (.lf 43578159 46136924)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39791529 39791529) (.lf 43556828 46094263)) (.spT (.lf 39758142 39758142) (.lf 43556828 46072995))) (.spC (.spT (.lf 39727002 39727002) (.lf 43535560 46030449)) (.spT (.lf 39698055 39698055) (.lf 43535560 46009191)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39671253 39671253) (.lf 43514334 45966738)) (.spT (.lf 39646546 39646546) (.lf 43514334 45945491))) (.spC (.spT (.lf 39623888 39623888) (.lf 43514334 45924244)) (.spT (.lf 39603235 39603235) (.lf 43514334 45902996)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39584543 39584543) (.lf 43514375 45882143)) (.spT (.lf 39567772 39567772) (.lf 43514375 45860896))) (.spC (.spT (.lf 39552881 39552881) (.lf 43514365 45839648)) (.spT (.lf 39539832 39539832) (.lf 43535623 45839648)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39528588 39528588) (.lf 43535643 45818360)) (.spT (.lf 39519113 39519113) (.lf 50233855 50233855))) (.spC (.spT (.lf 39511373 39511373) (.lf 50247104 50247104)) (.spT (.lf 39505334 39505334) (.lf 50262301 50262301)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39500964 39500964) (.lf 50279410 50279410)) (.spT (.lf 39498234 39498234) (.lf 50298398 50298398))) (.spC (.spT (.lf 39497112 39497112) (.lf 50319232 50319232)) (.spT (.lf 39497570 39497570) (.lf 50341882 50341882)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_126_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39499580 39499580) (.lf 50366317 50366317)) (.spT (.lf 39503117 39503117) (.lf 50392508 50392508))) (.spC (.spT (.lf 39508152 39508152) (.lf 50420427 50420427)) (.spT (.lf 39514663 39514663) (.lf 50450047 50450047)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_126 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40160276 40160276) (.lf 43770049 46520601)) (.spT (.lf 40132826 40132826) (.lf 43748677 46477857))) (.spT (.lf 40092962 40092962) (.lf 43727347 46435175))) (.spC (.spT (.lf 40042207 40042207) (.lf 43684686 46371226)) (.spT (.lf 39994127 39994127) (.lf 43663355 46328565)))) (.spC (.spC (.spT (.lf 39948652 39948652) (.lf 43642035 46285966)) (.spT (.lf 39905718 39905718) (.lf 43620736 46222069))) (.spC (.spT (.lf 39865259 39865259) (.lf 43599447 46179502)) (.spT (.lf 39827216 39827216) (.lf 43578159 46136924))))) (.spC (.spC (.spC (.spT (.lf 39791529 39791529) (.lf 43556828 46094263)) (.spT (.lf 39758142 39758142) (.lf 43556828 46072995))) (.spC (.spT (.lf 39727002 39727002) (.lf 43535560 46030449)) (.spT (.lf 39698055 39698055) (.lf 43535560 46009191)))) (.spC (.spC (.spT (.lf 39671253 39671253) (.lf 43514334 45966738)) (.spT (.lf 39646546 39646546) (.lf 43514334 45945491))) (.spC (.spT (.lf 39623888 39623888) (.lf 43514334 45924244)) (.spT (.lf 39603235 39603235) (.lf 43514334 45902996)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39584543 39584543) (.lf 43514375 45882143)) (.spT (.lf 39567772 39567772) (.lf 43514375 45860896))) (.spC (.spT (.lf 39552881 39552881) (.lf 43514365 45839648)) (.spT (.lf 39539832 39539832) (.lf 43535623 45839648)))) (.spC (.spC (.spT (.lf 39528588 39528588) (.lf 43535643 45818360)) (.spT (.lf 39519113 39519113) (.lf 50233855 50233855))) (.spC (.spT (.lf 39511373 39511373) (.lf 50247104 50247104)) (.spT (.lf 39505334 39505334) (.lf 50262301 50262301))))) (.spC (.spC (.spC (.spT (.lf 39500964 39500964) (.lf 50279410 50279410)) (.spT (.lf 39498234 39498234) (.lf 50298398 50298398))) (.spC (.spT (.lf 39497112 39497112) (.lf 50319232 50319232)) (.spT (.lf 39497570 39497570) (.lf 50341882 50341882)))) (.spC (.spC (.spT (.lf 39499580 39499580) (.lf 50366317 50366317)) (.spT (.lf 39503117 39503117) (.lf 50392508 50392508))) (.spC (.spT (.lf 39508152 39508152) (.lf 50420427 50420427)) (.spT (.lf 39514663 39514663) (.lf 50450047 50450047))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B1b_sub_126_p0 c4_B1b_sub_126_p1) c4_B1b_sub_126_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B1b_sub_126_p3 c4_B1b_sub_126_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B1b_sub_126_p5 c4_B1b_sub_126_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B1b_sub_126_p7 c4_B1b_sub_126_p8)))

private theorem c4_B1b_sub_127_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 63523725 67760675) (.lf 63523725 67760675)) (.lf 86671783 86671783)) (.spT (.spC (.lf 63554758 67719533) (.lf 63554758 67719533)) (.lf 86707098 86707098))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 63616823 67673159) (.lf 63616823 67673159)) (.lf 86759068 86759068)) (.spT (.spC (.lf 63678979 67662753) (.lf 63678979 67662753)) (.lf 86826918 86826918))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 63741105 67688229) (.lf 63741105 67688229)) (.lf 86909934 86909934)) (.spT (.spC (.lf 63834567 67672581) (.lf 63834567 67672581)) (.lf 87007461 87007461))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 63928029 67692986) (.lf 63928029 67692986)) (.lf 87118894 87118894)) (.spT (.spC (.lf 63732074 67459989) (.lf 63732074 67459989)) (.lf 87243675 87243675))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 63855512 67509645) (.lf 63855512 67509645)) (.lf 87381290 87381290)) (.spT (.spC (.lf 63980352 67560716) (.lf 63980352 67560716)) (.lf 87531266 87531266))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 64105436 67611886) (.lf 64105436 67611886)) (.lf 87693163 87693163)) (.spT (.spC (.lf 64230765 67699616) (.lf 64230765 67699616)) (.lf 87866578 87866578))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61057856 61057856) (.lf 64449846 67844608)) (.lf 64386968 67781730)) (.lf 88051134 88051134)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61141353 61141353) (.lf 64575910 67895966)) (.spT (.lf 61186194 61186194) (.lf 64638941 67958997))) (.lf 88246488 88246488)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61233054 61233054) (.lf 64733967 68010583)) (.spT (.lf 61281899 61281899) (.lf 64797153 68042176))) (.lf 88452319 88452319)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_127_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61332702 61332702) (.lf 64860493 68098950)) (.spT (.lf 61385432 61385432) (.lf 64923834 68130620))) (.lf 88668331 88668331)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_127 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 63523725 67760675) (.lf 63523725 67760675)) (.lf 86671783 86671783)) (.spT (.spC (.lf 63554758 67719533) (.lf 63554758 67719533)) (.lf 86707098 86707098))) (.spC (.spT (.spC (.lf 63616823 67673159) (.lf 63616823 67673159)) (.lf 86759068 86759068)) (.spT (.spC (.lf 63678979 67662753) (.lf 63678979 67662753)) (.lf 86826918 86826918)))) (.spC (.spC (.spT (.spC (.lf 63741105 67688229) (.lf 63741105 67688229)) (.lf 86909934 86909934)) (.spT (.spC (.lf 63834567 67672581) (.lf 63834567 67672581)) (.lf 87007461 87007461))) (.spC (.spT (.spC (.lf 63928029 67692986) (.lf 63928029 67692986)) (.lf 87118894 87118894)) (.spT (.spC (.lf 63732074 67459989) (.lf 63732074 67459989)) (.lf 87243675 87243675))))) (.spC (.spC (.spC (.spT (.spC (.lf 63855512 67509645) (.lf 63855512 67509645)) (.lf 87381290 87381290)) (.spT (.spC (.lf 63980352 67560716) (.lf 63980352 67560716)) (.lf 87531266 87531266))) (.spC (.spT (.spC (.lf 64105436 67611886) (.lf 64105436 67611886)) (.lf 87693163 87693163)) (.spT (.spC (.lf 64230765 67699616) (.lf 64230765 67699616)) (.lf 87866578 87866578)))) (.spC (.spC (.spT (.spC (.spT (.lf 61057856 61057856) (.lf 64449846 67844608)) (.lf 64386968 67781730)) (.lf 88051134 88051134)) (.spT (.spC (.spT (.lf 61141353 61141353) (.lf 64575910 67895966)) (.spT (.lf 61186194 61186194) (.lf 64638941 67958997))) (.lf 88246488 88246488))) (.spC (.spT (.spC (.spT (.lf 61233054 61233054) (.lf 64733967 68010583)) (.spT (.lf 61281899 61281899) (.lf 64797153 68042176))) (.lf 88452319 88452319)) (.spT (.spC (.spT (.lf 61332702 61332702) (.lf 64860493 68098950)) (.spT (.lf 61385432 61385432) (.lf 64923834 68130620))) (.lf 88668331 88668331)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B1b_sub_127_p0 c4_B1b_sub_127_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B1b_sub_127_p2 c4_B1b_sub_127_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B1b_sub_127_p4 c4_B1b_sub_127_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) c4_B1b_sub_127_p6 c4_B1b_sub_127_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) c4_B1b_sub_127_p8 c4_B1b_sub_127_p9))))

private theorem c4_B1b_sub_128_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107361747 107361747) (.lf 113224823 121085635)) (.spT (.lf 107457880 107457880) (.lf 113390842 121140975))) (.lf 159207404 159207404)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107573377 107573377) (.lf 113611984 121215993)) (.spT (.lf 107707353 107707353) (.lf 113834208 121327105))) (.lf 159755742 159755742)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107858993 107858993) (.lf 114057419 121438521)) (.spT (.lf 108027551 108027551) (.lf 114280623 121605925))) (.lf 160401900 160401900)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108212340 108212340) (.lf 114615430 121780866)) (.spT (.lf 108412724 108412724) (.lf 114839946 121949253))) (.lf 161138048 161138048)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108628121 108628121) (.lf 115229497 122187980)) (.spT (.lf 108857994 108857994) (.lf 115455216 122357270))) (.lf 161957577 161957577)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109101844 109101844) (.lf 115793131 122590611)) (.spT (.lf 109359215 109359215) (.lf 116133699 122817656))) (.lf 162854897 162854897)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109629685 109629685) (.lf 116505780 123106678)) (.spT (.lf 109912863 109912863) (.lf 116903993 123391116))) (.lf 163825274 163825274)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_128_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110208389 110208389) (.lf 117305329 123647991)) (.spT (.lf 110515933 110515933) (.lf 117648997 123934381))) (.lf 164864702 164864702)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_128 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 107361747 107361747) (.lf 113224823 121085635)) (.spT (.lf 107457880 107457880) (.lf 113390842 121140975))) (.lf 159207404 159207404)) (.spT (.spC (.spT (.lf 107573377 107573377) (.lf 113611984 121215993)) (.spT (.lf 107707353 107707353) (.lf 113834208 121327105))) (.lf 159755742 159755742))) (.spC (.spT (.spC (.spT (.lf 107858993 107858993) (.lf 114057419 121438521)) (.spT (.lf 108027551 108027551) (.lf 114280623 121605925))) (.lf 160401900 160401900)) (.spT (.spC (.spT (.lf 108212340 108212340) (.lf 114615430 121780866)) (.spT (.lf 108412724 108412724) (.lf 114839946 121949253))) (.lf 161138048 161138048)))) (.spC (.spC (.spT (.spC (.spT (.lf 108628121 108628121) (.lf 115229497 122187980)) (.spT (.lf 108857994 108857994) (.lf 115455216 122357270))) (.lf 161957577 161957577)) (.spT (.spC (.spT (.lf 109101844 109101844) (.lf 115793131 122590611)) (.spT (.lf 109359215 109359215) (.lf 116133699 122817656))) (.lf 162854897 162854897))) (.spC (.spT (.spC (.spT (.lf 109629685 109629685) (.lf 116505780 123106678)) (.spT (.lf 109912863 109912863) (.lf 116903993 123391116))) (.lf 163825274 163825274)) (.spT (.spC (.spT (.lf 110208389 110208389) (.lf 117305329 123647991)) (.spT (.lf 110515933 110515933) (.lf 117648997 123934381))) (.lf 164864702 164864702))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B1b_sub_128_p0 c4_B1b_sub_128_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B1b_sub_128_p2 c4_B1b_sub_128_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B1b_sub_128_p4 c4_B1b_sub_128_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B1b_sub_128_p6 c4_B1b_sub_128_p7)))

private theorem c4_B1b_sub_129_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200647459 200647459) (.lf 211557760 228408996)) (.spT (.lf 201449850 201449850) (.lf 212799782 229133509))) (.spC (.lf 290479829 314974868) (.lf 290479829 314974868))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_129_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202370458 202370458) (.lf 214049734 229866352)) (.spT (.lf 203399990 203399990) (.lf 215517264 230914587))) (.spC (.lf 294189296 317747329) (.lf 294189296 317747329))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_129_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204530615 204530615) (.lf 216779564 231969144)) (.spT (.lf 205755721 205755721) (.lf 218373532 233031789))) (.spC (.lf 298233266 320845617) (.lf 298233266 320845617))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_129_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207069726 207069726) (.lf 219974611 234308032)) (.spT (.lf 208467920 208467920) (.lf 221703292 235604543))) (.spC (.lf 303223389 324887696) (.lf 303223389 324887696))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_129 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 200647459 200647459) (.lf 211557760 228408996)) (.spT (.lf 201449850 201449850) (.lf 212799782 229133509))) (.spC (.lf 290479829 314974868) (.lf 290479829 314974868))) (.spT (.spC (.spT (.lf 202370458 202370458) (.lf 214049734 229866352)) (.spT (.lf 203399990 203399990) (.lf 215517264 230914587))) (.spC (.lf 294189296 317747329) (.lf 294189296 317747329)))) (.spC (.spT (.spC (.spT (.lf 204530615 204530615) (.lf 216779564 231969144)) (.spT (.lf 205755721 205755721) (.lf 218373532 233031789))) (.spC (.lf 298233266 320845617) (.lf 298233266 320845617))) (.spT (.spC (.spT (.lf 207069726 207069726) (.lf 219974611 234308032)) (.spT (.lf 208467920 208467920) (.lf 221703292 235604543))) (.spC (.lf 303223389 324887696) (.lf 303223389 324887696))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B1b_sub_129_p0 c4_B1b_sub_129_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B1b_sub_129_p2 c4_B1b_sub_129_p3))

private theorem c4_B1b_sub_130_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 367797996 402299990) (.lf 405846064 445896736)) (.spT (.lf 372682672 405718250) (.lf 411236051 449090802))) (.spC (.lf 560262910 622428055) (.lf 560262910 622428055))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_130_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 378520735 409815396) (.lf 417678052 453867378)) (.spT (.lf 385253317 414397293) (.lf 425107109 459232808))) (.spC (.lf 579160666 635940401) (.lf 579160666 635940401))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_130 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 367797996 402299990) (.lf 405846064 445896736)) (.spT (.lf 372682672 405718250) (.lf 411236051 449090802))) (.spC (.lf 560262910 622428055) (.lf 560262910 622428055))) (.spT (.spC (.spT (.lf 378520735 409815396) (.lf 417678052 453867378)) (.spT (.lf 385253317 414397293) (.lf 425107109 459232808))) (.spC (.lf 579160666 635940401) (.lf 579160666 635940401)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B1b_sub_130_p0 c4_B1b_sub_130_p1)

private theorem c4_B1b_sub_131_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 707983586 799578616) (.lf 707983586 799578616)) (.lf 854462948 976574512)) (.spT (.lf 731863985 814446344) (.lf 881706826 994257754))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_131_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 995274283 1154049771) (.lf 1061625902 1241136271)) (.spT (.lf 1025575625 1171053609) (.lf 1098524519 1261166948))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_131 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 707983586 799578616) (.lf 707983586 799578616)) (.lf 854462948 976574512)) (.spT (.lf 731863985 814446344) (.lf 881706826 994257754))) (.spC (.spT (.lf 995274283 1154049771) (.lf 1061625902 1241136271)) (.spT (.lf 1025575625 1171053609) (.lf 1098524519 1261166948)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B1b_sub_131_p0 c4_B1b_sub_131_p1)

theorem c4_B1b_sub_132 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1347842356 1600544241) (.lf 1347842356 1600544241)) (.spC (.lf 1601282799 1949024850) (.lf 1601282799 1949024850))) (.spT (.lf 1829215560 2286718531) (.spC (.lf 2046754123 2615863834) (.lf 2046754123 2615863834)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40160276 40160276) (.lf 43770049 46520601)) (.spT (.lf 40132826 40132826) (.lf 43748677 46477857))) (.spT (.lf 40092962 40092962) (.lf 43727347 46435175))) (.spC (.spT (.lf 40042207 40042207) (.lf 43684686 46371226)) (.spT (.lf 39994127 39994127) (.lf 43663355 46328565)))) (.spC (.spC (.spT (.lf 39948652 39948652) (.lf 43642035 46285966)) (.spT (.lf 39905718 39905718) (.lf 43620736 46222069))) (.spC (.spT (.lf 39865259 39865259) (.lf 43599447 46179502)) (.spT (.lf 39827216 39827216) (.lf 43578159 46136924))))) (.spC (.spC (.spC (.spT (.lf 39791529 39791529) (.lf 43556828 46094263)) (.spT (.lf 39758142 39758142) (.lf 43556828 46072995))) (.spC (.spT (.lf 39727002 39727002) (.lf 43535560 46030449)) (.spT (.lf 39698055 39698055) (.lf 43535560 46009191)))) (.spC (.spC (.spT (.lf 39671253 39671253) (.lf 43514334 45966738)) (.spT (.lf 39646546 39646546) (.lf 43514334 45945491))) (.spC (.spT (.lf 39623888 39623888) (.lf 43514334 45924244)) (.spT (.lf 39603235 39603235) (.lf 43514334 45902996)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39584543 39584543) (.lf 43514375 45882143)) (.spT (.lf 39567772 39567772) (.lf 43514375 45860896))) (.spC (.spT (.lf 39552881 39552881) (.lf 43514365 45839648)) (.spT (.lf 39539832 39539832) (.lf 43535623 45839648)))) (.spC (.spC (.spT (.lf 39528588 39528588) (.lf 43535643 45818360)) (.spT (.lf 39519113 39519113) (.lf 50233855 50233855))) (.spC (.spT (.lf 39511373 39511373) (.lf 50247104 50247104)) (.spT (.lf 39505334 39505334) (.lf 50262301 50262301))))) (.spC (.spC (.spC (.spT (.lf 39500964 39500964) (.lf 50279410 50279410)) (.spT (.lf 39498234 39498234) (.lf 50298398 50298398))) (.spC (.spT (.lf 39497112 39497112) (.lf 50319232 50319232)) (.spT (.lf 39497570 39497570) (.lf 50341882 50341882)))) (.spC (.spC (.spT (.lf 39499580 39499580) (.lf 50366317 50366317)) (.spT (.lf 39503117 39503117) (.lf 50392508 50392508))) (.spC (.spT (.lf 39508152 39508152) (.lf 50420427 50420427)) (.spT (.lf 39514663 39514663) (.lf 50450047 50450047))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 63523725 67760675) (.lf 63523725 67760675)) (.lf 86671783 86671783)) (.spT (.spC (.lf 63554758 67719533) (.lf 63554758 67719533)) (.lf 86707098 86707098))) (.spC (.spT (.spC (.lf 63616823 67673159) (.lf 63616823 67673159)) (.lf 86759068 86759068)) (.spT (.spC (.lf 63678979 67662753) (.lf 63678979 67662753)) (.lf 86826918 86826918)))) (.spC (.spC (.spT (.spC (.lf 63741105 67688229) (.lf 63741105 67688229)) (.lf 86909934 86909934)) (.spT (.spC (.lf 63834567 67672581) (.lf 63834567 67672581)) (.lf 87007461 87007461))) (.spC (.spT (.spC (.lf 63928029 67692986) (.lf 63928029 67692986)) (.lf 87118894 87118894)) (.spT (.spC (.lf 63732074 67459989) (.lf 63732074 67459989)) (.lf 87243675 87243675))))) (.spC (.spC (.spC (.spT (.spC (.lf 63855512 67509645) (.lf 63855512 67509645)) (.lf 87381290 87381290)) (.spT (.spC (.lf 63980352 67560716) (.lf 63980352 67560716)) (.lf 87531266 87531266))) (.spC (.spT (.spC (.lf 64105436 67611886) (.lf 64105436 67611886)) (.lf 87693163 87693163)) (.spT (.spC (.lf 64230765 67699616) (.lf 64230765 67699616)) (.lf 87866578 87866578)))) (.spC (.spC (.spT (.spC (.spT (.lf 61057856 61057856) (.lf 64449846 67844608)) (.lf 64386968 67781730)) (.lf 88051134 88051134)) (.spT (.spC (.spT (.lf 61141353 61141353) (.lf 64575910 67895966)) (.spT (.lf 61186194 61186194) (.lf 64638941 67958997))) (.lf 88246488 88246488))) (.spC (.spT (.spC (.spT (.lf 61233054 61233054) (.lf 64733967 68010583)) (.spT (.lf 61281899 61281899) (.lf 64797153 68042176))) (.lf 88452319 88452319)) (.spT (.spC (.spT (.lf 61332702 61332702) (.lf 64860493 68098950)) (.spT (.lf 61385432 61385432) (.lf 64923834 68130620))) (.lf 88668331 88668331)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 107361747 107361747) (.lf 113224823 121085635)) (.spT (.lf 107457880 107457880) (.lf 113390842 121140975))) (.lf 159207404 159207404)) (.spT (.spC (.spT (.lf 107573377 107573377) (.lf 113611984 121215993)) (.spT (.lf 107707353 107707353) (.lf 113834208 121327105))) (.lf 159755742 159755742))) (.spC (.spT (.spC (.spT (.lf 107858993 107858993) (.lf 114057419 121438521)) (.spT (.lf 108027551 108027551) (.lf 114280623 121605925))) (.lf 160401900 160401900)) (.spT (.spC (.spT (.lf 108212340 108212340) (.lf 114615430 121780866)) (.spT (.lf 108412724 108412724) (.lf 114839946 121949253))) (.lf 161138048 161138048)))) (.spC (.spC (.spT (.spC (.spT (.lf 108628121 108628121) (.lf 115229497 122187980)) (.spT (.lf 108857994 108857994) (.lf 115455216 122357270))) (.lf 161957577 161957577)) (.spT (.spC (.spT (.lf 109101844 109101844) (.lf 115793131 122590611)) (.spT (.lf 109359215 109359215) (.lf 116133699 122817656))) (.lf 162854897 162854897))) (.spC (.spT (.spC (.spT (.lf 109629685 109629685) (.lf 116505780 123106678)) (.spT (.lf 109912863 109912863) (.lf 116903993 123391116))) (.lf 163825274 163825274)) (.spT (.spC (.spT (.lf 110208389 110208389) (.lf 117305329 123647991)) (.spT (.lf 110515933 110515933) (.lf 117648997 123934381))) (.lf 164864702 164864702))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 200647459 200647459) (.lf 211557760 228408996)) (.spT (.lf 201449850 201449850) (.lf 212799782 229133509))) (.spC (.lf 290479829 314974868) (.lf 290479829 314974868))) (.spT (.spC (.spT (.lf 202370458 202370458) (.lf 214049734 229866352)) (.spT (.lf 203399990 203399990) (.lf 215517264 230914587))) (.spC (.lf 294189296 317747329) (.lf 294189296 317747329)))) (.spC (.spT (.spC (.spT (.lf 204530615 204530615) (.lf 216779564 231969144)) (.spT (.lf 205755721 205755721) (.lf 218373532 233031789))) (.spC (.lf 298233266 320845617) (.lf 298233266 320845617))) (.spT (.spC (.spT (.lf 207069726 207069726) (.lf 219974611 234308032)) (.spT (.lf 208467920 208467920) (.lf 221703292 235604543))) (.spC (.lf 303223389 324887696) (.lf 303223389 324887696))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 367797996 402299990) (.lf 405846064 445896736)) (.spT (.lf 372682672 405718250) (.lf 411236051 449090802))) (.spC (.lf 560262910 622428055) (.lf 560262910 622428055))) (.spT (.spC (.spT (.lf 378520735 409815396) (.lf 417678052 453867378)) (.spT (.lf 385253317 414397293) (.lf 425107109 459232808))) (.spC (.lf 579160666 635940401) (.lf 579160666 635940401)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 707983586 799578616) (.lf 707983586 799578616)) (.lf 854462948 976574512)) (.spT (.lf 731863985 814446344) (.lf 881706826 994257754))) (.spC (.spT (.lf 995274283 1154049771) (.lf 1061625902 1241136271)) (.spT (.lf 1025575625 1171053609) (.lf 1098524519 1261166948)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1347842356 1600544241) (.lf 1347842356 1600544241)) (.spC (.lf 1601282799 1949024850) (.lf 1601282799 1949024850))) (.spT (.lf 1829215560 2286718531) (.spC (.lf 2046754123 2615863834) (.lf 2046754123 2615863834)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B1b_sub_126, c4_B1b_sub_127, c4_B1b_sub_128, c4_B1b_sub_129, c4_B1b_sub_130, c4_B1b_sub_131, c4_B1b_sub_132, c4_B1b_bot_s1_3⟩
