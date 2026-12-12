-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P11_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:00.57454+00:00
-- url     : https://prove2.me/submissions/a41b2f11-a0b6-4d41-8c1f-021d5488bb54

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

private theorem c4_B0a_sub_170_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 36474715 36474715) (.lf 38784952 39152999)) (.spT (.lf 36460339 36460339) (.lf 38784952 39152999))) (.lf 49003602 49003602)) (.spT (.spT (.lf 36439086 36439086) (.lf 38803917 39207884)) (.lf 48984085 48984085))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36411324 36411324) (.lf 38728184 39096315)) (.spT (.lf 36384211 36384211) (.lf 38728184 39077386))) (.lf 48956243 48956243)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36357739 36357739) (.lf 38690400 39058577)) (.spT (.lf 36331900 36331900) (.lf 38690400 39020756))) (.lf 48921743 48921743)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36306684 36306684) (.lf 38652607 38999486)) (.spT (.lf 36282085 36282085) (.lf 38633706 38980585))) (.lf 48890171 48890171)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36258093 36258093) (.lf 38595997 38942962)) (.spT (.lf 36234701 36234701) (.lf 38595997 38942962))) (.lf 48861452 48861452)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36211902 36211902) (.lf 38558324 38905345)) (.spT (.lf 36189688 36189688) (.lf 38539459 38886480))) (.lf 48835517 48835517)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36168051 36168051) (.lf 38529852 38867639)) (.spT (.lf 36146985 36146985) (.lf 38511039 38848826))) (.lf 48812297 48812297)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36126482 36126482) (.lf 38492243 38827614)) (.spT (.lf 36106535 36106535) (.lf 38473439 38808810))) (.lf 48791727 48791727)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36087138 36087138) (.lf 38454781 38790123)) (.spT (.lf 36068284 36068284) (.lf 38454781 38771328))) (.lf 48773744 48773744)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36049966 36049966) (.lf 38426144 38752634)) (.spT (.lf 36032178 36032178) (.lf 38426144 38733890))) (.lf 48758288 48758288)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36014914 36014914) (.lf 38388646 38710190)) (.spT (.lf 35998167 35998167) (.lf 38388646 38710190))) (.lf 48745301 48745301)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35981932 35981932) (.lf 38369911 38691484)) (.spT (.lf 35966203 35966203) (.lf 38351184 38672758))) (.lf 48734727 48734727)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p12 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35950973 35950973) (.lf 38351194 38667849)) (.spT (.lf 35936237 35936237) (.lf 38332477 38649132))) (.lf 48726514 48726514)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p13 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35921990 35921990) (.lf 38313759 38630447)) (.spT (.lf 35908226 35908226) (.lf 38313759 38630447))) (.lf 48720609 48720609)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p14 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35894939 35894939) (.lf 38295061 38609254)) (.spT (.lf 35882125 35882125) (.lf 38295061 38609254))) (.lf 48716964 48716964)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_170_p15 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35869777 35869777) (.lf 38290073 38590546)) (.spT (.lf 35857892 35857892) (.lf 38271386 38571859))) (.lf 48715530 48715530)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_170 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36474715 36474715) (.lf 38784952 39152999)) (.spT (.lf 36460339 36460339) (.lf 38784952 39152999))) (.lf 49003602 49003602)) (.spT (.spT (.lf 36439086 36439086) (.lf 38803917 39207884)) (.lf 48984085 48984085))) (.spT (.spC (.spT (.lf 36411324 36411324) (.lf 38728184 39096315)) (.spT (.lf 36384211 36384211) (.lf 38728184 39077386))) (.lf 48956243 48956243))) (.spC (.spT (.spC (.spT (.lf 36357739 36357739) (.lf 38690400 39058577)) (.spT (.lf 36331900 36331900) (.lf 38690400 39020756))) (.lf 48921743 48921743)) (.spT (.spC (.spT (.lf 36306684 36306684) (.lf 38652607 38999486)) (.spT (.lf 36282085 36282085) (.lf 38633706 38980585))) (.lf 48890171 48890171)))) (.spC (.spC (.spT (.spC (.spT (.lf 36258093 36258093) (.lf 38595997 38942962)) (.spT (.lf 36234701 36234701) (.lf 38595997 38942962))) (.lf 48861452 48861452)) (.spT (.spC (.spT (.lf 36211902 36211902) (.lf 38558324 38905345)) (.spT (.lf 36189688 36189688) (.lf 38539459 38886480))) (.lf 48835517 48835517))) (.spC (.spT (.spC (.spT (.lf 36168051 36168051) (.lf 38529852 38867639)) (.spT (.lf 36146985 36146985) (.lf 38511039 38848826))) (.lf 48812297 48812297)) (.spT (.spC (.spT (.lf 36126482 36126482) (.lf 38492243 38827614)) (.spT (.lf 36106535 36106535) (.lf 38473439 38808810))) (.lf 48791727 48791727))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36087138 36087138) (.lf 38454781 38790123)) (.spT (.lf 36068284 36068284) (.lf 38454781 38771328))) (.lf 48773744 48773744)) (.spT (.spC (.spT (.lf 36049966 36049966) (.lf 38426144 38752634)) (.spT (.lf 36032178 36032178) (.lf 38426144 38733890))) (.lf 48758288 48758288))) (.spC (.spT (.spC (.spT (.lf 36014914 36014914) (.lf 38388646 38710190)) (.spT (.lf 35998167 35998167) (.lf 38388646 38710190))) (.lf 48745301 48745301)) (.spT (.spC (.spT (.lf 35981932 35981932) (.lf 38369911 38691484)) (.spT (.lf 35966203 35966203) (.lf 38351184 38672758))) (.lf 48734727 48734727)))) (.spC (.spC (.spT (.spC (.spT (.lf 35950973 35950973) (.lf 38351194 38667849)) (.spT (.lf 35936237 35936237) (.lf 38332477 38649132))) (.lf 48726514 48726514)) (.spT (.spC (.spT (.lf 35921990 35921990) (.lf 38313759 38630447)) (.spT (.lf 35908226 35908226) (.lf 38313759 38630447))) (.lf 48720609 48720609))) (.spC (.spT (.spC (.spT (.lf 35894939 35894939) (.lf 38295061 38609254)) (.spT (.lf 35882125 35882125) (.lf 38295061 38609254))) (.lf 48716964 48716964)) (.spT (.spC (.spT (.lf 35869777 35869777) (.lf 38290073 38590546)) (.spT (.lf 35857892 35857892) (.lf 38271386 38571859))) (.lf 48715530 48715530)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p0 c4_B0a_sub_170_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p2 c4_B0a_sub_170_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p4 c4_B0a_sub_170_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p6 c4_B0a_sub_170_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p8 c4_B0a_sub_170_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p10 c4_B0a_sub_170_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p12 c4_B0a_sub_170_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B0a_sub_170_p14 c4_B0a_sub_170_p15))))

private theorem c4_B0a_sub_171_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35846464 35846464) (.lf 38271623 38572250)) (.spT (.lf 35835488 35835488) (.lf 38252945 38553572))) (.lf 48716262 48716262)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35824959 35824959) (.lf 38257909 38553551)) (.spT (.lf 35814873 35814873) (.lf 38257909 38534852))) (.lf 48719117 48719117)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35805225 35805225) (.lf 38229240 38524841)) (.spT (.lf 35796010 35796010) (.lf 38229240 38524841))) (.lf 48724050 48724050)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35787224 35787224) (.lf 38229240 38513754)) (.spT (.lf 35778863 35778863) (.lf 38229240 38513754))) (.lf 48731022 48731022)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35770922 35770922) (.lf 38210583 38503660)) (.spT (.lf 35763397 35763397) (.lf 38210583 38503660))) (.lf 48739994 48739994)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35756283 35756283) (.lf 38210583 38503660)) (.spT (.lf 35749578 35749578) (.lf 38210583 38485002))) (.lf 48750927 48750927)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35743276 35743276) (.lf 38191925 38485002)) (.spT (.lf 35737374 35737374) (.lf 38191925 38485002))) (.lf 48763785 48763785)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35731869 35731869) (.lf 38191925 38485002)) (.spT (.lf 35726755 35726755) (.lf 38191925 38466345))) (.lf 48778533 48778533)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35722029 35722029) (.lf 38191889 38466276)) (.spT (.lf 35717689 35717689) (.lf 38191889 38466276))) (.lf 48795137 48795137)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35713730 35713730) (.lf 38191889 38466276)) (.spT (.lf 35710148 35710148) (.lf 38191889 38466276))) (.lf 48813565 48813565)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35706940 35706940) (.lf 38181716 38463742)) (.spT (.lf 35704104 35704104) (.lf 38181716 38463742))) (.lf 48833784 48833784)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35701634 35701634) (.lf 38181716 38461175)) (.spT (.lf 35699529 35699529) (.lf 38200351 38461175))) (.lf 48855765 48855765)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p12 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35697785 35697785) (.lf 38200351 38458567)) (.spT (.lf 35696398 35696398) (.lf 38200351 38458567))) (.lf 48879479 48879479)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p13 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35695366 35695366) (.lf 38200351 38458537)) (.spT (.lf 35694686 35694686) (.lf 38200351 38477190))) (.lf 48904897 48904897)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p14 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35694354 35694354) (.lf 38200351 38477190)) (.spT (.lf 35694368 35694368) (.lf 38200351 38477190))) (.lf 48931992 48931992)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_171_p15 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35694724 35694724) (.lf 38219012 38477169)) (.spT (.lf 35695420 35695420) (.lf 38219012 38477169))) (.lf 48960737 48960737)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_171 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35846464 35846464) (.lf 38271623 38572250)) (.spT (.lf 35835488 35835488) (.lf 38252945 38553572))) (.lf 48716262 48716262)) (.spT (.spC (.spT (.lf 35824959 35824959) (.lf 38257909 38553551)) (.spT (.lf 35814873 35814873) (.lf 38257909 38534852))) (.lf 48719117 48719117))) (.spC (.spT (.spC (.spT (.lf 35805225 35805225) (.lf 38229240 38524841)) (.spT (.lf 35796010 35796010) (.lf 38229240 38524841))) (.lf 48724050 48724050)) (.spT (.spC (.spT (.lf 35787224 35787224) (.lf 38229240 38513754)) (.spT (.lf 35778863 35778863) (.lf 38229240 38513754))) (.lf 48731022 48731022)))) (.spC (.spC (.spT (.spC (.spT (.lf 35770922 35770922) (.lf 38210583 38503660)) (.spT (.lf 35763397 35763397) (.lf 38210583 38503660))) (.lf 48739994 48739994)) (.spT (.spC (.spT (.lf 35756283 35756283) (.lf 38210583 38503660)) (.spT (.lf 35749578 35749578) (.lf 38210583 38485002))) (.lf 48750927 48750927))) (.spC (.spT (.spC (.spT (.lf 35743276 35743276) (.lf 38191925 38485002)) (.spT (.lf 35737374 35737374) (.lf 38191925 38485002))) (.lf 48763785 48763785)) (.spT (.spC (.spT (.lf 35731869 35731869) (.lf 38191925 38485002)) (.spT (.lf 35726755 35726755) (.lf 38191925 38466345))) (.lf 48778533 48778533))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35722029 35722029) (.lf 38191889 38466276)) (.spT (.lf 35717689 35717689) (.lf 38191889 38466276))) (.lf 48795137 48795137)) (.spT (.spC (.spT (.lf 35713730 35713730) (.lf 38191889 38466276)) (.spT (.lf 35710148 35710148) (.lf 38191889 38466276))) (.lf 48813565 48813565))) (.spC (.spT (.spC (.spT (.lf 35706940 35706940) (.lf 38181716 38463742)) (.spT (.lf 35704104 35704104) (.lf 38181716 38463742))) (.lf 48833784 48833784)) (.spT (.spC (.spT (.lf 35701634 35701634) (.lf 38181716 38461175)) (.spT (.lf 35699529 35699529) (.lf 38200351 38461175))) (.lf 48855765 48855765)))) (.spC (.spC (.spT (.spC (.spT (.lf 35697785 35697785) (.lf 38200351 38458567)) (.spT (.lf 35696398 35696398) (.lf 38200351 38458567))) (.lf 48879479 48879479)) (.spT (.spC (.spT (.lf 35695366 35695366) (.lf 38200351 38458537)) (.spT (.lf 35694686 35694686) (.lf 38200351 38477190))) (.lf 48904897 48904897))) (.spC (.spT (.spC (.spT (.lf 35694354 35694354) (.lf 38200351 38477190)) (.spT (.lf 35694368 35694368) (.lf 38200351 38477190))) (.lf 48931992 48931992)) (.spT (.spC (.spT (.lf 35694724 35694724) (.lf 38219012 38477169)) (.spT (.lf 35695420 35695420) (.lf 38219012 38477169))) (.lf 48960737 48960737)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p0 c4_B0a_sub_171_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p2 c4_B0a_sub_171_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p4 c4_B0a_sub_171_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p6 c4_B0a_sub_171_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p8 c4_B0a_sub_171_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p10 c4_B0a_sub_171_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p12 c4_B0a_sub_171_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B0a_sub_171_p14 c4_B0a_sub_171_p15))))

private theorem c4_B0a_sub_172_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩
      (.spC (.spC (.spT (.lf 59032479 59032479) (.lf 69061356 69061356)) (.spT (.lf 59020084 59020084) (.lf 69056084 69056084))) (.spT (.lf 59003087 59003087) (.lf 69049932 69049932))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 79090232 79090232) (.lf 83507736 84662759)) (.spT (.lf 79092083 79092083) (.lf 83548532 84662759))) (.spT (.lf 79096777 79096777) (.lf 83548532 84662759))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58983344 58983344) (.lf 69044946 69044946)) (.spT (.lf 58966861 58966861) (.lf 69043551 69043551))) (.spC (.spT (.lf 79106547 79106547) (.lf 83570223 84684310)) (.spT (.lf 79120241 79120241) (.lf 83570223 84684310)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58953556 58953556) (.lf 69045660 69045660)) (.spT (.lf 58943353 58943353) (.lf 69051189 69051189))) (.spC (.spT (.lf 79137764 79137764) (.lf 83632310 84710397)) (.spT (.lf 79159025 79159025) (.lf 83632310 84751273)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58936177 58936177) (.lf 69060057 69060057)) (.spT (.lf 58931957 58931957) (.lf 69072187 69072187))) (.spC (.spT (.lf 79183937 79183937) (.lf 83673166 84751353)) (.spT (.lf 79212417 79212417) (.lf 83754958 84792249)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58930624 58930624) (.lf 69087504 69087504)) (.spT (.lf 58932113 58932113) (.lf 69105938 69105938))) (.spC (.spT (.lf 79244385 79244385) (.lf 83795674 84852766)) (.spT (.lf 79279763 79279763) (.lf 83836590 84893682)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58936360 58936360) (.lf 69127420 69127420)) (.spT (.lf 58943305 58943305) (.lf 69151884 69151884))) (.spC (.spT (.lf 79318479 79318479) (.lf 83877586 84934858)) (.spT (.lf 79360462 79360462) (.lf 83918542 84975814)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58952890 58952890) (.lf 69179266 69179266)) (.spT (.lf 58965059 58965059) (.lf 69209508 69209508))) (.spC (.spT (.lf 79405643 79405643) (.lf 84000534 85022047)) (.spT (.lf 79453957 79453957) (.lf 84041549 85063063)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_172_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58979757 58979757) (.lf 69242549 69242549)) (.spT (.lf 58996932 58996932) (.lf 69278335 69278335))) (.spC (.spT (.lf 79505342 79505342) (.lf 84144824 85125463)) (.spT (.lf 79559737 79559737) (.lf 84185951 85207716)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_172 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59032479 59032479) (.lf 69061356 69061356)) (.spT (.lf 59020084 59020084) (.lf 69056084 69056084))) (.spT (.lf 59003087 59003087) (.lf 69049932 69049932))) (.spC (.spC (.spT (.lf 79090232 79090232) (.lf 83507736 84662759)) (.spT (.lf 79092083 79092083) (.lf 83548532 84662759))) (.spT (.lf 79096777 79096777) (.lf 83548532 84662759)))) (.spT (.spC (.spT (.lf 58983344 58983344) (.lf 69044946 69044946)) (.spT (.lf 58966861 58966861) (.lf 69043551 69043551))) (.spC (.spT (.lf 79106547 79106547) (.lf 83570223 84684310)) (.spT (.lf 79120241 79120241) (.lf 83570223 84684310))))) (.spC (.spT (.spC (.spT (.lf 58953556 58953556) (.lf 69045660 69045660)) (.spT (.lf 58943353 58943353) (.lf 69051189 69051189))) (.spC (.spT (.lf 79137764 79137764) (.lf 83632310 84710397)) (.spT (.lf 79159025 79159025) (.lf 83632310 84751273)))) (.spT (.spC (.spT (.lf 58936177 58936177) (.lf 69060057 69060057)) (.spT (.lf 58931957 58931957) (.lf 69072187 69072187))) (.spC (.spT (.lf 79183937 79183937) (.lf 83673166 84751353)) (.spT (.lf 79212417 79212417) (.lf 83754958 84792249)))))) (.spC (.spC (.spT (.spC (.spT (.lf 58930624 58930624) (.lf 69087504 69087504)) (.spT (.lf 58932113 58932113) (.lf 69105938 69105938))) (.spC (.spT (.lf 79244385 79244385) (.lf 83795674 84852766)) (.spT (.lf 79279763 79279763) (.lf 83836590 84893682)))) (.spT (.spC (.spT (.lf 58936360 58936360) (.lf 69127420 69127420)) (.spT (.lf 58943305 58943305) (.lf 69151884 69151884))) (.spC (.spT (.lf 79318479 79318479) (.lf 83877586 84934858)) (.spT (.lf 79360462 79360462) (.lf 83918542 84975814))))) (.spC (.spT (.spC (.spT (.lf 58952890 58952890) (.lf 69179266 69179266)) (.spT (.lf 58965059 58965059) (.lf 69209508 69209508))) (.spC (.spT (.lf 79405643 79405643) (.lf 84000534 85022047)) (.spT (.lf 79453957 79453957) (.lf 84041549 85063063)))) (.spT (.spC (.spT (.lf 58979757 58979757) (.lf 69242549 69242549)) (.spT (.lf 58996932 58996932) (.lf 69278335 69278335))) (.spC (.spT (.lf 79505342 79505342) (.lf 84144824 85125463)) (.spT (.lf 79559737 79559737) (.lf 84185951 85207716))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B0a_sub_172_p0 c4_B0a_sub_172_p1) c4_B0a_sub_172_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) c4_B0a_sub_172_p3 c4_B0a_sub_172_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) c4_B0a_sub_172_p5 c4_B0a_sub_172_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) c4_B0a_sub_172_p7 c4_B0a_sub_172_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36474715 36474715) (.lf 38784952 39152999)) (.spT (.lf 36460339 36460339) (.lf 38784952 39152999))) (.lf 49003602 49003602)) (.spT (.spT (.lf 36439086 36439086) (.lf 38803917 39207884)) (.lf 48984085 48984085))) (.spT (.spC (.spT (.lf 36411324 36411324) (.lf 38728184 39096315)) (.spT (.lf 36384211 36384211) (.lf 38728184 39077386))) (.lf 48956243 48956243))) (.spC (.spT (.spC (.spT (.lf 36357739 36357739) (.lf 38690400 39058577)) (.spT (.lf 36331900 36331900) (.lf 38690400 39020756))) (.lf 48921743 48921743)) (.spT (.spC (.spT (.lf 36306684 36306684) (.lf 38652607 38999486)) (.spT (.lf 36282085 36282085) (.lf 38633706 38980585))) (.lf 48890171 48890171)))) (.spC (.spC (.spT (.spC (.spT (.lf 36258093 36258093) (.lf 38595997 38942962)) (.spT (.lf 36234701 36234701) (.lf 38595997 38942962))) (.lf 48861452 48861452)) (.spT (.spC (.spT (.lf 36211902 36211902) (.lf 38558324 38905345)) (.spT (.lf 36189688 36189688) (.lf 38539459 38886480))) (.lf 48835517 48835517))) (.spC (.spT (.spC (.spT (.lf 36168051 36168051) (.lf 38529852 38867639)) (.spT (.lf 36146985 36146985) (.lf 38511039 38848826))) (.lf 48812297 48812297)) (.spT (.spC (.spT (.lf 36126482 36126482) (.lf 38492243 38827614)) (.spT (.lf 36106535 36106535) (.lf 38473439 38808810))) (.lf 48791727 48791727))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36087138 36087138) (.lf 38454781 38790123)) (.spT (.lf 36068284 36068284) (.lf 38454781 38771328))) (.lf 48773744 48773744)) (.spT (.spC (.spT (.lf 36049966 36049966) (.lf 38426144 38752634)) (.spT (.lf 36032178 36032178) (.lf 38426144 38733890))) (.lf 48758288 48758288))) (.spC (.spT (.spC (.spT (.lf 36014914 36014914) (.lf 38388646 38710190)) (.spT (.lf 35998167 35998167) (.lf 38388646 38710190))) (.lf 48745301 48745301)) (.spT (.spC (.spT (.lf 35981932 35981932) (.lf 38369911 38691484)) (.spT (.lf 35966203 35966203) (.lf 38351184 38672758))) (.lf 48734727 48734727)))) (.spC (.spC (.spT (.spC (.spT (.lf 35950973 35950973) (.lf 38351194 38667849)) (.spT (.lf 35936237 35936237) (.lf 38332477 38649132))) (.lf 48726514 48726514)) (.spT (.spC (.spT (.lf 35921990 35921990) (.lf 38313759 38630447)) (.spT (.lf 35908226 35908226) (.lf 38313759 38630447))) (.lf 48720609 48720609))) (.spC (.spT (.spC (.spT (.lf 35894939 35894939) (.lf 38295061 38609254)) (.spT (.lf 35882125 35882125) (.lf 38295061 38609254))) (.lf 48716964 48716964)) (.spT (.spC (.spT (.lf 35869777 35869777) (.lf 38290073 38590546)) (.spT (.lf 35857892 35857892) (.lf 38271386 38571859))) (.lf 48715530 48715530)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35846464 35846464) (.lf 38271623 38572250)) (.spT (.lf 35835488 35835488) (.lf 38252945 38553572))) (.lf 48716262 48716262)) (.spT (.spC (.spT (.lf 35824959 35824959) (.lf 38257909 38553551)) (.spT (.lf 35814873 35814873) (.lf 38257909 38534852))) (.lf 48719117 48719117))) (.spC (.spT (.spC (.spT (.lf 35805225 35805225) (.lf 38229240 38524841)) (.spT (.lf 35796010 35796010) (.lf 38229240 38524841))) (.lf 48724050 48724050)) (.spT (.spC (.spT (.lf 35787224 35787224) (.lf 38229240 38513754)) (.spT (.lf 35778863 35778863) (.lf 38229240 38513754))) (.lf 48731022 48731022)))) (.spC (.spC (.spT (.spC (.spT (.lf 35770922 35770922) (.lf 38210583 38503660)) (.spT (.lf 35763397 35763397) (.lf 38210583 38503660))) (.lf 48739994 48739994)) (.spT (.spC (.spT (.lf 35756283 35756283) (.lf 38210583 38503660)) (.spT (.lf 35749578 35749578) (.lf 38210583 38485002))) (.lf 48750927 48750927))) (.spC (.spT (.spC (.spT (.lf 35743276 35743276) (.lf 38191925 38485002)) (.spT (.lf 35737374 35737374) (.lf 38191925 38485002))) (.lf 48763785 48763785)) (.spT (.spC (.spT (.lf 35731869 35731869) (.lf 38191925 38485002)) (.spT (.lf 35726755 35726755) (.lf 38191925 38466345))) (.lf 48778533 48778533))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35722029 35722029) (.lf 38191889 38466276)) (.spT (.lf 35717689 35717689) (.lf 38191889 38466276))) (.lf 48795137 48795137)) (.spT (.spC (.spT (.lf 35713730 35713730) (.lf 38191889 38466276)) (.spT (.lf 35710148 35710148) (.lf 38191889 38466276))) (.lf 48813565 48813565))) (.spC (.spT (.spC (.spT (.lf 35706940 35706940) (.lf 38181716 38463742)) (.spT (.lf 35704104 35704104) (.lf 38181716 38463742))) (.lf 48833784 48833784)) (.spT (.spC (.spT (.lf 35701634 35701634) (.lf 38181716 38461175)) (.spT (.lf 35699529 35699529) (.lf 38200351 38461175))) (.lf 48855765 48855765)))) (.spC (.spC (.spT (.spC (.spT (.lf 35697785 35697785) (.lf 38200351 38458567)) (.spT (.lf 35696398 35696398) (.lf 38200351 38458567))) (.lf 48879479 48879479)) (.spT (.spC (.spT (.lf 35695366 35695366) (.lf 38200351 38458537)) (.spT (.lf 35694686 35694686) (.lf 38200351 38477190))) (.lf 48904897 48904897))) (.spC (.spT (.spC (.spT (.lf 35694354 35694354) (.lf 38200351 38477190)) (.spT (.lf 35694368 35694368) (.lf 38200351 38477190))) (.lf 48931992 48931992)) (.spT (.spC (.spT (.lf 35694724 35694724) (.lf 38219012 38477169)) (.spT (.lf 35695420 35695420) (.lf 38219012 38477169))) (.lf 48960737 48960737)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59032479 59032479) (.lf 69061356 69061356)) (.spT (.lf 59020084 59020084) (.lf 69056084 69056084))) (.spT (.lf 59003087 59003087) (.lf 69049932 69049932))) (.spC (.spC (.spT (.lf 79090232 79090232) (.lf 83507736 84662759)) (.spT (.lf 79092083 79092083) (.lf 83548532 84662759))) (.spT (.lf 79096777 79096777) (.lf 83548532 84662759)))) (.spT (.spC (.spT (.lf 58983344 58983344) (.lf 69044946 69044946)) (.spT (.lf 58966861 58966861) (.lf 69043551 69043551))) (.spC (.spT (.lf 79106547 79106547) (.lf 83570223 84684310)) (.spT (.lf 79120241 79120241) (.lf 83570223 84684310))))) (.spC (.spT (.spC (.spT (.lf 58953556 58953556) (.lf 69045660 69045660)) (.spT (.lf 58943353 58943353) (.lf 69051189 69051189))) (.spC (.spT (.lf 79137764 79137764) (.lf 83632310 84710397)) (.spT (.lf 79159025 79159025) (.lf 83632310 84751273)))) (.spT (.spC (.spT (.lf 58936177 58936177) (.lf 69060057 69060057)) (.spT (.lf 58931957 58931957) (.lf 69072187 69072187))) (.spC (.spT (.lf 79183937 79183937) (.lf 83673166 84751353)) (.spT (.lf 79212417 79212417) (.lf 83754958 84792249)))))) (.spC (.spC (.spT (.spC (.spT (.lf 58930624 58930624) (.lf 69087504 69087504)) (.spT (.lf 58932113 58932113) (.lf 69105938 69105938))) (.spC (.spT (.lf 79244385 79244385) (.lf 83795674 84852766)) (.spT (.lf 79279763 79279763) (.lf 83836590 84893682)))) (.spT (.spC (.spT (.lf 58936360 58936360) (.lf 69127420 69127420)) (.spT (.lf 58943305 58943305) (.lf 69151884 69151884))) (.spC (.spT (.lf 79318479 79318479) (.lf 83877586 84934858)) (.spT (.lf 79360462 79360462) (.lf 83918542 84975814))))) (.spC (.spT (.spC (.spT (.lf 58952890 58952890) (.lf 69179266 69179266)) (.spT (.lf 58965059 58965059) (.lf 69209508 69209508))) (.spC (.spT (.lf 79405643 79405643) (.lf 84000534 85022047)) (.spT (.lf 79453957 79453957) (.lf 84041549 85063063)))) (.spT (.spC (.spT (.lf 58979757 58979757) (.lf 69242549 69242549)) (.spT (.lf 58996932 58996932) (.lf 69278335 69278335))) (.spC (.spT (.lf 79505342 79505342) (.lf 84144824 85125463)) (.spT (.lf 79559737 79559737) (.lf 84185951 85207716))))))) = true) :=
  ⟨c4_B0a_sub_170, c4_B0a_sub_171, c4_B0a_sub_172⟩
