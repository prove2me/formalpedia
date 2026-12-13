-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:06:33.90907+00:00
-- url     : https://prove2.me/submissions/301be54b-5ca5-406f-b110-83fcd59433c6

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

private theorem c4_B7_sub_82_p0 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16066650 19481787) (.lf 18611143 22607878)) (.spT (.lf 15993951 19445366) (.lf 18611143 22571457))) (.lf 28852698 35057797)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p1 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16041454 19418103) (.lf 18581956 22539291)) (.spT (.lf 15961087 19383402) (.lf 18572901 22503069))) (.lf 28931345 35077946)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p2 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15945507 19349613) (.lf 18554772 22466234)) (.spT (.lf 15937729 19314928) (.lf 18545721 22430030))) (.lf 28917205 35016863)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p3 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15922176 19287744) (.lf 18527623 22399805)) (.spT (.lf 15914402 19244030) (.lf 18518576 22354572))) (.lf 28903092 34944309)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p4 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15898868 19183228) (.lf 18500501 22326868)) (.spT (.lf 15898868 19183193) (.lf 18500501 22290699))) (.lf 28888993 34883337)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p5 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15883326 19146445) (.lf 18482416 22250913)) (.spT (.lf 15867785 19113313) (.lf 18464331 22214744))) (.lf 28888993 34825466)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p6 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15837401 19057442) (.lf 18470956 22196061)) (.spT (.lf 15821980 18988486) (.lf 18452970 22160091))) (.lf 28967442 34764568)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p7 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15806548 18954796) (.lf 18434972 22123306)) (.spT (.lf 15762853 18920387) (.lf 18425983 22087353))) (.lf 28953297 34703653)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p8 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15755171 18900016) (.lf 18417004 22065438)) (.spT (.lf 15747482 18865608) (.lf 18408016 22029485))) (.lf 28860808 34645791)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p9 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15729554 18841025) (.lf 18387058 22001301)) (.spT (.lf 15729554 18805253) (.lf 18387058 21965528))) (.lf 28953311 34599539)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p10 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15721873 18787834) (.lf 18378080 21946567)) (.spT (.lf 15650084 18752079) (.lf 18378080 21910812))) (.lf 29031631 34538654)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p11 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15634860 18726778) (.lf 18360202 21882438)) (.spT (.lf 15691286 18694096) (.lf 18342325 21846683))) (.lf 29031631 34492403)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p12 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15619640 18665782) (.lf 18342329 21818370)) (.spT (.lf 15604416 18633100) (.lf 18324452 21782615))) (.lf 29031638 34446215)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p13 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15604416 18611069) (.lf 18324452 21760584)) (.spT (.lf 15589192 18578386) (.lf 18306574 21724829))) (.lf 29031638 34388429)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p14 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15589192 18558974) (.lf 18306574 21705416)) (.spT (.lf 15573968 18535230) (.lf 18288697 21678600))) (.lf 29031638 34342200)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_82_p15 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15573968 18506879) (.lf 18288697 21650249)) (.spT (.lf 15558745 18474197) (.lf 18270819 21614494))) (.lf 29031638 34295972)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_82 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16066650 19481787) (.lf 18611143 22607878)) (.spT (.lf 15993951 19445366) (.lf 18611143 22571457))) (.lf 28852698 35057797)) (.spT (.spC (.spT (.lf 16041454 19418103) (.lf 18581956 22539291)) (.spT (.lf 15961087 19383402) (.lf 18572901 22503069))) (.lf 28931345 35077946))) (.spC (.spT (.spC (.spT (.lf 15945507 19349613) (.lf 18554772 22466234)) (.spT (.lf 15937729 19314928) (.lf 18545721 22430030))) (.lf 28917205 35016863)) (.spT (.spC (.spT (.lf 15922176 19287744) (.lf 18527623 22399805)) (.spT (.lf 15914402 19244030) (.lf 18518576 22354572))) (.lf 28903092 34944309)))) (.spC (.spC (.spT (.spC (.spT (.lf 15898868 19183228) (.lf 18500501 22326868)) (.spT (.lf 15898868 19183193) (.lf 18500501 22290699))) (.lf 28888993 34883337)) (.spT (.spC (.spT (.lf 15883326 19146445) (.lf 18482416 22250913)) (.spT (.lf 15867785 19113313) (.lf 18464331 22214744))) (.lf 28888993 34825466))) (.spC (.spT (.spC (.spT (.lf 15837401 19057442) (.lf 18470956 22196061)) (.spT (.lf 15821980 18988486) (.lf 18452970 22160091))) (.lf 28967442 34764568)) (.spT (.spC (.spT (.lf 15806548 18954796) (.lf 18434972 22123306)) (.spT (.lf 15762853 18920387) (.lf 18425983 22087353))) (.lf 28953297 34703653))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15755171 18900016) (.lf 18417004 22065438)) (.spT (.lf 15747482 18865608) (.lf 18408016 22029485))) (.lf 28860808 34645791)) (.spT (.spC (.spT (.lf 15729554 18841025) (.lf 18387058 22001301)) (.spT (.lf 15729554 18805253) (.lf 18387058 21965528))) (.lf 28953311 34599539))) (.spC (.spT (.spC (.spT (.lf 15721873 18787834) (.lf 18378080 21946567)) (.spT (.lf 15650084 18752079) (.lf 18378080 21910812))) (.lf 29031631 34538654)) (.spT (.spC (.spT (.lf 15634860 18726778) (.lf 18360202 21882438)) (.spT (.lf 15691286 18694096) (.lf 18342325 21846683))) (.lf 29031631 34492403)))) (.spC (.spC (.spT (.spC (.spT (.lf 15619640 18665782) (.lf 18342329 21818370)) (.spT (.lf 15604416 18633100) (.lf 18324452 21782615))) (.lf 29031638 34446215)) (.spT (.spC (.spT (.lf 15604416 18611069) (.lf 18324452 21760584)) (.spT (.lf 15589192 18578386) (.lf 18306574 21724829))) (.lf 29031638 34388429))) (.spC (.spT (.spC (.spT (.lf 15589192 18558974) (.lf 18306574 21705416)) (.spT (.lf 15573968 18535230) (.lf 18288697 21678600))) (.lf 29031638 34342200)) (.spT (.spC (.spT (.lf 15573968 18506879) (.lf 18288697 21650249)) (.spT (.lf 15558745 18474197) (.lf 18270819 21614494))) (.lf 29031638 34295972)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p0 c4_B7_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p2 c4_B7_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p4 c4_B7_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p6 c4_B7_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p8 c4_B7_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p10 c4_B7_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p12 c4_B7_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B7_sub_82_p14 c4_B7_sub_82_p15))))

private theorem c4_B7_sub_83_p0 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15558711 18461266) (.lf 18270780 21601556)) (.spT (.lf 15558711 18425511) (.lf 18270780 21565801))) (.lf 29124033 34342779)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p1 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15551081 18407123) (.lf 18261820 21545874)) (.spT (.lf 15543465 18381831) (.lf 18252876 21519044))) (.lf 29045758 34311207)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p2 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15533157 18355637) (.lf 18240772 21490770)) (.spT (.lf 15533157 18328943) (.lf 18240772 21464076))) (.lf 29138261 34265001)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p3 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15529695 18237628) (.lf 18236707 21443299)) (.spT (.lf 15529695 18202217) (.lf 18236707 21407888))) (.lf 29230763 34322815)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p4 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15450998 18189743) (.lf 18227906 21393867)) (.spT (.lf 15507116 18157428) (.lf 18210192 21358438))) (.lf 29245050 34279677)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p5 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15435983 18140437) (.lf 18210192 21341447)) (.spT (.lf 15428475 18115422) (.lf 18201334 21314876))) (.lf 29245050 34244972)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p6 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15357401 18015294) (.lf 18201365 21285852)) (.spT (.lf 15413478 18000756) (.lf 18183642 21268129))) (.lf 29259337 34213403)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p7 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15342459 17971741) (.lf 18183655 21239116)) (.spT (.lf 15334978 17955602) (.lf 18174789 21221385))) (.lf 29273623 34181846)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p8 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15334931 17935933) (.lf 18174733 21201705)) (.spT (.lf 15334931 17909336) (.lf 18174733 21175108))) (.lf 29273533 34135529)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p9 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15327450 17884607) (.lf 18165867 21148787)) (.spT (.lf 15327450 17866867) (.lf 18165867 21131047))) (.lf 29287826 34115536)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p10 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15390870 17848343) (.lf 18156971 21110924)) (.spT (.lf 15319944 17821720) (.lf 18156971 21084301))) (.lf 29302099 34083992)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p11 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15312446 17803105) (.lf 18148084 21064089)) (.spT (.lf 15312446 17785347) (.lf 18148084 21046331))) (.lf 29316414 34052373)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p12 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15304965 17766655) (.lf 18139218 21026046)) (.spT (.lf 15304965 17748889) (.lf 18139218 21008279))) (.lf 29330792 34020700)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p13 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15297441 17724105) (.lf 18130300 20981894)) (.spT (.lf 15297441 17706330) (.lf 18130300 20964119))) (.lf 29345113 34000668)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p14 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15289913 17687676) (.lf 18121378 20943861)) (.spT (.lf 15289913 17669892) (.lf 18121378 20926077))) (.lf 29359456 33968998)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_83_p15 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15282370 17645065) (.lf 18112438 20899644)) (.spT (.lf 15282370 17627273) (.lf 18112438 20881852))) (.lf 29373799 33948937)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_83 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15558711 18461266) (.lf 18270780 21601556)) (.spT (.lf 15558711 18425511) (.lf 18270780 21565801))) (.lf 29124033 34342779)) (.spT (.spC (.spT (.lf 15551081 18407123) (.lf 18261820 21545874)) (.spT (.lf 15543465 18381831) (.lf 18252876 21519044))) (.lf 29045758 34311207))) (.spC (.spT (.spC (.spT (.lf 15533157 18355637) (.lf 18240772 21490770)) (.spT (.lf 15533157 18328943) (.lf 18240772 21464076))) (.lf 29138261 34265001)) (.spT (.spC (.spT (.lf 15529695 18237628) (.lf 18236707 21443299)) (.spT (.lf 15529695 18202217) (.lf 18236707 21407888))) (.lf 29230763 34322815)))) (.spC (.spC (.spT (.spC (.spT (.lf 15450998 18189743) (.lf 18227906 21393867)) (.spT (.lf 15507116 18157428) (.lf 18210192 21358438))) (.lf 29245050 34279677)) (.spT (.spC (.spT (.lf 15435983 18140437) (.lf 18210192 21341447)) (.spT (.lf 15428475 18115422) (.lf 18201334 21314876))) (.lf 29245050 34244972))) (.spC (.spT (.spC (.spT (.lf 15357401 18015294) (.lf 18201365 21285852)) (.spT (.lf 15413478 18000756) (.lf 18183642 21268129))) (.lf 29259337 34213403)) (.spT (.spC (.spT (.lf 15342459 17971741) (.lf 18183655 21239116)) (.spT (.lf 15334978 17955602) (.lf 18174789 21221385))) (.lf 29273623 34181846))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15334931 17935933) (.lf 18174733 21201705)) (.spT (.lf 15334931 17909336) (.lf 18174733 21175108))) (.lf 29273533 34135529)) (.spT (.spC (.spT (.lf 15327450 17884607) (.lf 18165867 21148787)) (.spT (.lf 15327450 17866867) (.lf 18165867 21131047))) (.lf 29287826 34115536))) (.spC (.spT (.spC (.spT (.lf 15390870 17848343) (.lf 18156971 21110924)) (.spT (.lf 15319944 17821720) (.lf 18156971 21084301))) (.lf 29302099 34083992)) (.spT (.spC (.spT (.lf 15312446 17803105) (.lf 18148084 21064089)) (.spT (.lf 15312446 17785347) (.lf 18148084 21046331))) (.lf 29316414 34052373)))) (.spC (.spC (.spT (.spC (.spT (.lf 15304965 17766655) (.lf 18139218 21026046)) (.spT (.lf 15304965 17748889) (.lf 18139218 21008279))) (.lf 29330792 34020700)) (.spT (.spC (.spT (.lf 15297441 17724105) (.lf 18130300 20981894)) (.spT (.lf 15297441 17706330) (.lf 18130300 20964119))) (.lf 29345113 34000668))) (.spC (.spT (.spC (.spT (.lf 15289913 17687676) (.lf 18121378 20943861)) (.spT (.lf 15289913 17669892) (.lf 18121378 20926077))) (.lf 29359456 33968998)) (.spT (.spC (.spT (.lf 15282370 17645065) (.lf 18112438 20899644)) (.spT (.lf 15282370 17627273) (.lf 18112438 20881852))) (.lf 29373799 33948937)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p0 c4_B7_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p2 c4_B7_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p4 c4_B7_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p6 c4_B7_sub_83_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p8 c4_B7_sub_83_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p10 c4_B7_sub_83_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p12 c4_B7_sub_83_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B7_sub_83_p14 c4_B7_sub_83_p15))))

private theorem c4_B7_sub_84_p0 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39101249 47616219) (.lf 44291680 53844737)) (.spT (.lf 39139453 47566859) (.lf 44334955 53801462))) (.spC (.spT (.lf 39177703 47517396) (.lf 44378283 53758092)) (.spT (.lf 39235148 47486555) (.lf 44443353 53736402)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p1 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39273352 47458726) (.lf 44486628 53714659)) (.spT (.lf 39330937 47427810) (.lf 44551858 53692915))) (.spC (.spT (.lf 39388617 47396869) (.lf 44617194 53671162)) (.spT (.lf 39427101 47347146) (.lf 44660787 53627569)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p2 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39484680 47337887) (.lf 44726009 53627482)) (.spT (.lf 39542575 47306804) (.lf 44791590 53605622))) (.spC (.spT (.lf 39600518 47275693) (.lf 44857224 53583740)) (.spT (.lf 39658555 47244534) (.lf 44922965 53561826)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p3 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39628837 47235271) (.lf 44988835 53561826)) (.spT (.lf 39686915 47204021) (.lf 45054769 53539848))) (.spC (.spT (.lf 39745060 47194739) (.lf 45120778 53539848)) (.spT (.lf 39803337 47163382) (.lf 45186937 53517795)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p4 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39860455 47153592) (.lf 45251780 53517123)) (.spT (.lf 39849828 47141151) (.lf 45340249 53517123))) (.spC (.spT (.lf 39908211 47131809) (.lf 45406676 53517123)) (.spT (.lf 39966728 47122447) (.lf 45473255 53517123)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p5 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40044865 47109945) (.lf 45562157 53517123)) (.spT (.lf 40103553 47100555) (.lf 45628932 53517123))) (.spC (.spT (.lf 40182005 47088002) (.lf 45718192 53517123)) (.spT (.lf 40240894 47078580) (.lf 45785195 53517123)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p6 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40319603 47088212) (.lf 45874748 53539349)) (.spT (.lf 40398429 47075600) (.lf 45964435 53539349))) (.spC (.spT (.lf 40457684 47066086) (.lf 46031853 53539316)) (.spT (.lf 40536780 47075930) (.lf 46121847 53561814)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_84_p7 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40615877 47085784) (.lf 46211842 53584324)) (.spT (.lf 40695243 47073085) (.lf 46302143 53584324))) (.spC (.spT (.lf 40774843 47082969) (.lf 46392710 53606943)) (.spT (.lf 40834601 47073407) (.lf 46460701 53606943)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_84 :
    evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39101249 47616219) (.lf 44291680 53844737)) (.spT (.lf 39139453 47566859) (.lf 44334955 53801462))) (.spC (.spT (.lf 39177703 47517396) (.lf 44378283 53758092)) (.spT (.lf 39235148 47486555) (.lf 44443353 53736402)))) (.spC (.spC (.spT (.lf 39273352 47458726) (.lf 44486628 53714659)) (.spT (.lf 39330937 47427810) (.lf 44551858 53692915))) (.spC (.spT (.lf 39388617 47396869) (.lf 44617194 53671162)) (.spT (.lf 39427101 47347146) (.lf 44660787 53627569))))) (.spC (.spC (.spC (.spT (.lf 39484680 47337887) (.lf 44726009 53627482)) (.spT (.lf 39542575 47306804) (.lf 44791590 53605622))) (.spC (.spT (.lf 39600518 47275693) (.lf 44857224 53583740)) (.spT (.lf 39658555 47244534) (.lf 44922965 53561826)))) (.spC (.spC (.spT (.lf 39628837 47235271) (.lf 44988835 53561826)) (.spT (.lf 39686915 47204021) (.lf 45054769 53539848))) (.spC (.spT (.lf 39745060 47194739) (.lf 45120778 53539848)) (.spT (.lf 39803337 47163382) (.lf 45186937 53517795)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39860455 47153592) (.lf 45251780 53517123)) (.spT (.lf 39849828 47141151) (.lf 45340249 53517123))) (.spC (.spT (.lf 39908211 47131809) (.lf 45406676 53517123)) (.spT (.lf 39966728 47122447) (.lf 45473255 53517123)))) (.spC (.spC (.spT (.lf 40044865 47109945) (.lf 45562157 53517123)) (.spT (.lf 40103553 47100555) (.lf 45628932 53517123))) (.spC (.spT (.lf 40182005 47088002) (.lf 45718192 53517123)) (.spT (.lf 40240894 47078580) (.lf 45785195 53517123))))) (.spC (.spC (.spC (.spT (.lf 40319603 47088212) (.lf 45874748 53539349)) (.spT (.lf 40398429 47075600) (.lf 45964435 53539349))) (.spC (.spT (.lf 40457684 47066086) (.lf 46031853 53539316)) (.spT (.lf 40536780 47075930) (.lf 46121847 53561814)))) (.spC (.spC (.spT (.lf 40615877 47085784) (.lf 46211842 53584324)) (.spT (.lf 40695243 47073085) (.lf 46302143 53584324))) (.spC (.spT (.lf 40774843 47082969) (.lf 46392710 53606943)) (.spT (.lf 40834601 47073407) (.lf 46460701 53606943))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B7_sub_84_p0 c4_B7_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B7_sub_84_p2 c4_B7_sub_84_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B7_sub_84_p4 c4_B7_sub_84_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B7_sub_84_p6 c4_B7_sub_84_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16066650 19481787) (.lf 18611143 22607878)) (.spT (.lf 15993951 19445366) (.lf 18611143 22571457))) (.lf 28852698 35057797)) (.spT (.spC (.spT (.lf 16041454 19418103) (.lf 18581956 22539291)) (.spT (.lf 15961087 19383402) (.lf 18572901 22503069))) (.lf 28931345 35077946))) (.spC (.spT (.spC (.spT (.lf 15945507 19349613) (.lf 18554772 22466234)) (.spT (.lf 15937729 19314928) (.lf 18545721 22430030))) (.lf 28917205 35016863)) (.spT (.spC (.spT (.lf 15922176 19287744) (.lf 18527623 22399805)) (.spT (.lf 15914402 19244030) (.lf 18518576 22354572))) (.lf 28903092 34944309)))) (.spC (.spC (.spT (.spC (.spT (.lf 15898868 19183228) (.lf 18500501 22326868)) (.spT (.lf 15898868 19183193) (.lf 18500501 22290699))) (.lf 28888993 34883337)) (.spT (.spC (.spT (.lf 15883326 19146445) (.lf 18482416 22250913)) (.spT (.lf 15867785 19113313) (.lf 18464331 22214744))) (.lf 28888993 34825466))) (.spC (.spT (.spC (.spT (.lf 15837401 19057442) (.lf 18470956 22196061)) (.spT (.lf 15821980 18988486) (.lf 18452970 22160091))) (.lf 28967442 34764568)) (.spT (.spC (.spT (.lf 15806548 18954796) (.lf 18434972 22123306)) (.spT (.lf 15762853 18920387) (.lf 18425983 22087353))) (.lf 28953297 34703653))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15755171 18900016) (.lf 18417004 22065438)) (.spT (.lf 15747482 18865608) (.lf 18408016 22029485))) (.lf 28860808 34645791)) (.spT (.spC (.spT (.lf 15729554 18841025) (.lf 18387058 22001301)) (.spT (.lf 15729554 18805253) (.lf 18387058 21965528))) (.lf 28953311 34599539))) (.spC (.spT (.spC (.spT (.lf 15721873 18787834) (.lf 18378080 21946567)) (.spT (.lf 15650084 18752079) (.lf 18378080 21910812))) (.lf 29031631 34538654)) (.spT (.spC (.spT (.lf 15634860 18726778) (.lf 18360202 21882438)) (.spT (.lf 15691286 18694096) (.lf 18342325 21846683))) (.lf 29031631 34492403)))) (.spC (.spC (.spT (.spC (.spT (.lf 15619640 18665782) (.lf 18342329 21818370)) (.spT (.lf 15604416 18633100) (.lf 18324452 21782615))) (.lf 29031638 34446215)) (.spT (.spC (.spT (.lf 15604416 18611069) (.lf 18324452 21760584)) (.spT (.lf 15589192 18578386) (.lf 18306574 21724829))) (.lf 29031638 34388429))) (.spC (.spT (.spC (.spT (.lf 15589192 18558974) (.lf 18306574 21705416)) (.spT (.lf 15573968 18535230) (.lf 18288697 21678600))) (.lf 29031638 34342200)) (.spT (.spC (.spT (.lf 15573968 18506879) (.lf 18288697 21650249)) (.spT (.lf 15558745 18474197) (.lf 18270819 21614494))) (.lf 29031638 34295972)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15558711 18461266) (.lf 18270780 21601556)) (.spT (.lf 15558711 18425511) (.lf 18270780 21565801))) (.lf 29124033 34342779)) (.spT (.spC (.spT (.lf 15551081 18407123) (.lf 18261820 21545874)) (.spT (.lf 15543465 18381831) (.lf 18252876 21519044))) (.lf 29045758 34311207))) (.spC (.spT (.spC (.spT (.lf 15533157 18355637) (.lf 18240772 21490770)) (.spT (.lf 15533157 18328943) (.lf 18240772 21464076))) (.lf 29138261 34265001)) (.spT (.spC (.spT (.lf 15529695 18237628) (.lf 18236707 21443299)) (.spT (.lf 15529695 18202217) (.lf 18236707 21407888))) (.lf 29230763 34322815)))) (.spC (.spC (.spT (.spC (.spT (.lf 15450998 18189743) (.lf 18227906 21393867)) (.spT (.lf 15507116 18157428) (.lf 18210192 21358438))) (.lf 29245050 34279677)) (.spT (.spC (.spT (.lf 15435983 18140437) (.lf 18210192 21341447)) (.spT (.lf 15428475 18115422) (.lf 18201334 21314876))) (.lf 29245050 34244972))) (.spC (.spT (.spC (.spT (.lf 15357401 18015294) (.lf 18201365 21285852)) (.spT (.lf 15413478 18000756) (.lf 18183642 21268129))) (.lf 29259337 34213403)) (.spT (.spC (.spT (.lf 15342459 17971741) (.lf 18183655 21239116)) (.spT (.lf 15334978 17955602) (.lf 18174789 21221385))) (.lf 29273623 34181846))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15334931 17935933) (.lf 18174733 21201705)) (.spT (.lf 15334931 17909336) (.lf 18174733 21175108))) (.lf 29273533 34135529)) (.spT (.spC (.spT (.lf 15327450 17884607) (.lf 18165867 21148787)) (.spT (.lf 15327450 17866867) (.lf 18165867 21131047))) (.lf 29287826 34115536))) (.spC (.spT (.spC (.spT (.lf 15390870 17848343) (.lf 18156971 21110924)) (.spT (.lf 15319944 17821720) (.lf 18156971 21084301))) (.lf 29302099 34083992)) (.spT (.spC (.spT (.lf 15312446 17803105) (.lf 18148084 21064089)) (.spT (.lf 15312446 17785347) (.lf 18148084 21046331))) (.lf 29316414 34052373)))) (.spC (.spC (.spT (.spC (.spT (.lf 15304965 17766655) (.lf 18139218 21026046)) (.spT (.lf 15304965 17748889) (.lf 18139218 21008279))) (.lf 29330792 34020700)) (.spT (.spC (.spT (.lf 15297441 17724105) (.lf 18130300 20981894)) (.spT (.lf 15297441 17706330) (.lf 18130300 20964119))) (.lf 29345113 34000668))) (.spC (.spT (.spC (.spT (.lf 15289913 17687676) (.lf 18121378 20943861)) (.spT (.lf 15289913 17669892) (.lf 18121378 20926077))) (.lf 29359456 33968998)) (.spT (.spC (.spT (.lf 15282370 17645065) (.lf 18112438 20899644)) (.spT (.lf 15282370 17627273) (.lf 18112438 20881852))) (.lf 29373799 33948937)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39101249 47616219) (.lf 44291680 53844737)) (.spT (.lf 39139453 47566859) (.lf 44334955 53801462))) (.spC (.spT (.lf 39177703 47517396) (.lf 44378283 53758092)) (.spT (.lf 39235148 47486555) (.lf 44443353 53736402)))) (.spC (.spC (.spT (.lf 39273352 47458726) (.lf 44486628 53714659)) (.spT (.lf 39330937 47427810) (.lf 44551858 53692915))) (.spC (.spT (.lf 39388617 47396869) (.lf 44617194 53671162)) (.spT (.lf 39427101 47347146) (.lf 44660787 53627569))))) (.spC (.spC (.spC (.spT (.lf 39484680 47337887) (.lf 44726009 53627482)) (.spT (.lf 39542575 47306804) (.lf 44791590 53605622))) (.spC (.spT (.lf 39600518 47275693) (.lf 44857224 53583740)) (.spT (.lf 39658555 47244534) (.lf 44922965 53561826)))) (.spC (.spC (.spT (.lf 39628837 47235271) (.lf 44988835 53561826)) (.spT (.lf 39686915 47204021) (.lf 45054769 53539848))) (.spC (.spT (.lf 39745060 47194739) (.lf 45120778 53539848)) (.spT (.lf 39803337 47163382) (.lf 45186937 53517795)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39860455 47153592) (.lf 45251780 53517123)) (.spT (.lf 39849828 47141151) (.lf 45340249 53517123))) (.spC (.spT (.lf 39908211 47131809) (.lf 45406676 53517123)) (.spT (.lf 39966728 47122447) (.lf 45473255 53517123)))) (.spC (.spC (.spT (.lf 40044865 47109945) (.lf 45562157 53517123)) (.spT (.lf 40103553 47100555) (.lf 45628932 53517123))) (.spC (.spT (.lf 40182005 47088002) (.lf 45718192 53517123)) (.spT (.lf 40240894 47078580) (.lf 45785195 53517123))))) (.spC (.spC (.spC (.spT (.lf 40319603 47088212) (.lf 45874748 53539349)) (.spT (.lf 40398429 47075600) (.lf 45964435 53539349))) (.spC (.spT (.lf 40457684 47066086) (.lf 46031853 53539316)) (.spT (.lf 40536780 47075930) (.lf 46121847 53561814)))) (.spC (.spC (.spT (.lf 40615877 47085784) (.lf 46211842 53584324)) (.spT (.lf 40695243 47073085) (.lf 46302143 53584324))) (.spC (.spT (.lf 40774843 47082969) (.lf 46392710 53606943)) (.spT (.lf 40834601 47073407) (.lf 46460701 53606943))))))) = true) :=
  ⟨c4_B7_sub_82, c4_B7_sub_83, c4_B7_sub_84⟩
