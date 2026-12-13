-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P10_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:17.879828+00:00
-- url     : https://prove2.me/submissions/c3ddeb06-15f3-4cdf-90c6-5360c9004f03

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

private theorem c4_B0a_sub_149_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34147567 34147567) (.lf 36424181 36787122)) (.spT (.lf 34127034 34127034) (.lf 36406404 36769345))) (.lf 46472209 46472209)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34106728 34106728) (.lf 36388628 36751630)) (.spT (.lf 34086645 34086645) (.lf 36370869 36733871))) (.lf 46436141 46436141)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34066785 34066785) (.lf 36353109 36716173)) (.spT (.lf 34047145 34047145) (.lf 36335367 36698431))) (.lf 46401131 46401131)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34027723 34027723) (.lf 36317626 36680751)) (.spT (.lf 34008518 34008518) (.lf 36299901 36663026))) (.lf 46367163 46367163)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33989527 33989527) (.lf 36282176 36645382)) (.spT (.lf 33970750 33970750) (.lf 36264469 36627675))) (.lf 46334219 46334219)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33952183 33952183) (.lf 36246770 36610007)) (.spT (.lf 33933827 33933827) (.lf 36229072 36592308))) (.lf 46302282 46302282)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33915678 33915678) (.lf 36211399 36557035)) (.spT (.lf 33897735 33897735) (.lf 36193718 36539354))) (.lf 46271336 46271336)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33879996 33879996) (.lf 36176054 36521768)) (.spT (.lf 33862460 33862460) (.lf 36158390 36504104))) (.lf 46241365 46241365)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33845125 33845125) (.lf 36140665 36486310)) (.spT (.lf 33827989 33827989) (.lf 36123009 36468655))) (.lf 46212353 46212353)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33811052 33811052) (.lf 36105388 36451112)) (.spT (.lf 33794310 33794310) (.lf 36087750 36433474))) (.lf 46184285 46184285)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33777763 33777763) (.lf 36087750 36433513)) (.spT (.lf 33761410 33761410) (.lf 36070120 36415884))) (.lf 46157147 46157147)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33745247 33745247) (.lf 36052517 36395936)) (.spT (.lf 33729275 33729275) (.lf 36034896 36378315))) (.lf 46130923 46130923)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p12 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33713492 33713492) (.lf 36025323 36371194)) (.spT (.lf 33697895 33697895) (.lf 36007759 36353629))) (.lf 46105600 46105600)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p13 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33682484 33682484) (.lf 35990177 36338495)) (.spT (.lf 33667258 33667258) (.lf 35972621 36320939))) (.lf 46081163 46081163)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p14 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33652214 33652214) (.lf 35955047 36303394)) (.spT (.lf 33637351 33637351) (.lf 35955047 36285846))) (.lf 46057599 46057599)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_149_p15 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33622669 33622669) (.lf 35937500 36281041)) (.spT (.lf 33608165 33608165) (.lf 35919961 36263502))) (.lf 46034896 46034896)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_149 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34147567 34147567) (.lf 36424181 36787122)) (.spT (.lf 34127034 34127034) (.lf 36406404 36769345))) (.lf 46472209 46472209)) (.spT (.spC (.spT (.lf 34106728 34106728) (.lf 36388628 36751630)) (.spT (.lf 34086645 34086645) (.lf 36370869 36733871))) (.lf 46436141 46436141))) (.spC (.spT (.spC (.spT (.lf 34066785 34066785) (.lf 36353109 36716173)) (.spT (.lf 34047145 34047145) (.lf 36335367 36698431))) (.lf 46401131 46401131)) (.spT (.spC (.spT (.lf 34027723 34027723) (.lf 36317626 36680751)) (.spT (.lf 34008518 34008518) (.lf 36299901 36663026))) (.lf 46367163 46367163)))) (.spC (.spC (.spT (.spC (.spT (.lf 33989527 33989527) (.lf 36282176 36645382)) (.spT (.lf 33970750 33970750) (.lf 36264469 36627675))) (.lf 46334219 46334219)) (.spT (.spC (.spT (.lf 33952183 33952183) (.lf 36246770 36610007)) (.spT (.lf 33933827 33933827) (.lf 36229072 36592308))) (.lf 46302282 46302282))) (.spC (.spT (.spC (.spT (.lf 33915678 33915678) (.lf 36211399 36557035)) (.spT (.lf 33897735 33897735) (.lf 36193718 36539354))) (.lf 46271336 46271336)) (.spT (.spC (.spT (.lf 33879996 33879996) (.lf 36176054 36521768)) (.spT (.lf 33862460 33862460) (.lf 36158390 36504104))) (.lf 46241365 46241365))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33845125 33845125) (.lf 36140665 36486310)) (.spT (.lf 33827989 33827989) (.lf 36123009 36468655))) (.lf 46212353 46212353)) (.spT (.spC (.spT (.lf 33811052 33811052) (.lf 36105388 36451112)) (.spT (.lf 33794310 33794310) (.lf 36087750 36433474))) (.lf 46184285 46184285))) (.spC (.spT (.spC (.spT (.lf 33777763 33777763) (.lf 36087750 36433513)) (.spT (.lf 33761410 33761410) (.lf 36070120 36415884))) (.lf 46157147 46157147)) (.spT (.spC (.spT (.lf 33745247 33745247) (.lf 36052517 36395936)) (.spT (.lf 33729275 33729275) (.lf 36034896 36378315))) (.lf 46130923 46130923)))) (.spC (.spC (.spT (.spC (.spT (.lf 33713492 33713492) (.lf 36025323 36371194)) (.spT (.lf 33697895 33697895) (.lf 36007759 36353629))) (.lf 46105600 46105600)) (.spT (.spC (.spT (.lf 33682484 33682484) (.lf 35990177 36338495)) (.spT (.lf 33667258 33667258) (.lf 35972621 36320939))) (.lf 46081163 46081163))) (.spC (.spT (.spC (.spT (.lf 33652214 33652214) (.lf 35955047 36303394)) (.spT (.lf 33637351 33637351) (.lf 35955047 36285846))) (.lf 46057599 46057599)) (.spT (.spC (.spT (.lf 33622669 33622669) (.lf 35937500 36281041)) (.spT (.lf 33608165 33608165) (.lf 35919961 36263502))) (.lf 46034896 46034896)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p0 c4_B0a_sub_149_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p2 c4_B0a_sub_149_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p4 c4_B0a_sub_149_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p6 c4_B0a_sub_149_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p8 c4_B0a_sub_149_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p10 c4_B0a_sub_149_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p12 c4_B0a_sub_149_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B0a_sub_149_p14 c4_B0a_sub_149_p15))))

private theorem c4_B0a_sub_150_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33593838 33593838) (.lf 35902933 36251168)) (.spT (.lf 33579687 33579687) (.lf 35902933 36233646))) (.lf 46013039 46013039)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33565710 33565710) (.lf 35885402 36211325)) (.spT (.lf 33551907 33551907) (.lf 35867888 36211325))) (.lf 45992017 45992017)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33538276 33538276) (.lf 35850392 36193859)) (.spT (.lf 33524815 33524815) (.lf 35850392 36176354))) (.lf 45971817 45971817)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33511523 33511523) (.lf 35832895 36158897)) (.spT (.lf 33498400 33498400) (.lf 35815399 36158897))) (.lf 45952427 45952427)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33485444 33485444) (.lf 35815416 36141446)) (.spT (.lf 33472653 33472653) (.lf 35797928 36123958))) (.lf 45933835 45933835)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33460026 33460026) (.lf 35780457 36106526)) (.spT (.lf 33447563 33447563) (.lf 35780457 36106526))) (.lf 45916030 45916030)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33435261 33435261) (.lf 35758152 36086677)) (.spT (.lf 33423121 33423121) (.lf 35758152 36086677))) (.lf 45899000 45899000)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33411140 33411140) (.lf 35740692 36069245)) (.spT (.lf 33399318 33399318) (.lf 35723249 36051802))) (.lf 45882734 45882734)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33387653 33387653) (.lf 35728035 36051816)) (.spT (.lf 33376144 33376144) (.lf 35710582 36034363))) (.lf 45867223 45867223)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33364790 33364790) (.lf 35693145 36016956)) (.spT (.lf 33353590 33353590) (.lf 35693145 36016956))) (.lf 45852454 45852454)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33342544 33342544) (.lf 35683453 35994704)) (.spT (.lf 33331649 33331649) (.lf 35666046 35994704))) (.lf 45838418 45838418)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33320905 33320905) (.lf 35666038 35977325)) (.spT (.lf 33310310 33310310) (.lf 35648640 35977325))) (.lf 45825105 45825105)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p12 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33299864 33299864) (.lf 35648640 35959963)) (.spT (.lf 33289566 33289566) (.lf 35631250 35942574))) (.lf 45812505 45812505)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p13 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33279415 33279415) (.lf 35631233 35942593)) (.spT (.lf 33269409 33269409) (.lf 35613852 35925212))) (.lf 45800608 45800608)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p14 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33259548 33259548) (.lf 35613844 35925240)) (.spT (.lf 33249830 33249830) (.lf 35596471 35907867))) (.lf 45789405 45789405)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_150_p15 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33240255 33240255) (.lf 35596471 35902992)) (.spT (.lf 33230822 33230822) (.lf 35579098 35885619))) (.lf 45778887 45778887)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_150 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33593838 33593838) (.lf 35902933 36251168)) (.spT (.lf 33579687 33579687) (.lf 35902933 36233646))) (.lf 46013039 46013039)) (.spT (.spC (.spT (.lf 33565710 33565710) (.lf 35885402 36211325)) (.spT (.lf 33551907 33551907) (.lf 35867888 36211325))) (.lf 45992017 45992017))) (.spC (.spT (.spC (.spT (.lf 33538276 33538276) (.lf 35850392 36193859)) (.spT (.lf 33524815 33524815) (.lf 35850392 36176354))) (.lf 45971817 45971817)) (.spT (.spC (.spT (.lf 33511523 33511523) (.lf 35832895 36158897)) (.spT (.lf 33498400 33498400) (.lf 35815399 36158897))) (.lf 45952427 45952427)))) (.spC (.spC (.spT (.spC (.spT (.lf 33485444 33485444) (.lf 35815416 36141446)) (.spT (.lf 33472653 33472653) (.lf 35797928 36123958))) (.lf 45933835 45933835)) (.spT (.spC (.spT (.lf 33460026 33460026) (.lf 35780457 36106526)) (.spT (.lf 33447563 33447563) (.lf 35780457 36106526))) (.lf 45916030 45916030))) (.spC (.spT (.spC (.spT (.lf 33435261 33435261) (.lf 35758152 36086677)) (.spT (.lf 33423121 33423121) (.lf 35758152 36086677))) (.lf 45899000 45899000)) (.spT (.spC (.spT (.lf 33411140 33411140) (.lf 35740692 36069245)) (.spT (.lf 33399318 33399318) (.lf 35723249 36051802))) (.lf 45882734 45882734))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33387653 33387653) (.lf 35728035 36051816)) (.spT (.lf 33376144 33376144) (.lf 35710582 36034363))) (.lf 45867223 45867223)) (.spT (.spC (.spT (.lf 33364790 33364790) (.lf 35693145 36016956)) (.spT (.lf 33353590 33353590) (.lf 35693145 36016956))) (.lf 45852454 45852454))) (.spC (.spT (.spC (.spT (.lf 33342544 33342544) (.lf 35683453 35994704)) (.spT (.lf 33331649 33331649) (.lf 35666046 35994704))) (.lf 45838418 45838418)) (.spT (.spC (.spT (.lf 33320905 33320905) (.lf 35666038 35977325)) (.spT (.lf 33310310 33310310) (.lf 35648640 35977325))) (.lf 45825105 45825105)))) (.spC (.spC (.spT (.spC (.spT (.lf 33299864 33299864) (.lf 35648640 35959963)) (.spT (.lf 33289566 33289566) (.lf 35631250 35942574))) (.lf 45812505 45812505)) (.spT (.spC (.spT (.lf 33279415 33279415) (.lf 35631233 35942593)) (.spT (.lf 33269409 33269409) (.lf 35613852 35925212))) (.lf 45800608 45800608))) (.spC (.spT (.spC (.spT (.lf 33259548 33259548) (.lf 35613844 35925240)) (.spT (.lf 33249830 33249830) (.lf 35596471 35907867))) (.lf 45789405 45789405)) (.spT (.spC (.spT (.lf 33240255 33240255) (.lf 35596471 35902992)) (.spT (.lf 33230822 33230822) (.lf 35579098 35885619))) (.lf 45778887 45778887)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p0 c4_B0a_sub_150_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p2 c4_B0a_sub_150_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p4 c4_B0a_sub_150_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p6 c4_B0a_sub_150_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p8 c4_B0a_sub_150_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p10 c4_B0a_sub_150_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p12 c4_B0a_sub_150_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B0a_sub_150_p14 c4_B0a_sub_150_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34147567 34147567) (.lf 36424181 36787122)) (.spT (.lf 34127034 34127034) (.lf 36406404 36769345))) (.lf 46472209 46472209)) (.spT (.spC (.spT (.lf 34106728 34106728) (.lf 36388628 36751630)) (.spT (.lf 34086645 34086645) (.lf 36370869 36733871))) (.lf 46436141 46436141))) (.spC (.spT (.spC (.spT (.lf 34066785 34066785) (.lf 36353109 36716173)) (.spT (.lf 34047145 34047145) (.lf 36335367 36698431))) (.lf 46401131 46401131)) (.spT (.spC (.spT (.lf 34027723 34027723) (.lf 36317626 36680751)) (.spT (.lf 34008518 34008518) (.lf 36299901 36663026))) (.lf 46367163 46367163)))) (.spC (.spC (.spT (.spC (.spT (.lf 33989527 33989527) (.lf 36282176 36645382)) (.spT (.lf 33970750 33970750) (.lf 36264469 36627675))) (.lf 46334219 46334219)) (.spT (.spC (.spT (.lf 33952183 33952183) (.lf 36246770 36610007)) (.spT (.lf 33933827 33933827) (.lf 36229072 36592308))) (.lf 46302282 46302282))) (.spC (.spT (.spC (.spT (.lf 33915678 33915678) (.lf 36211399 36557035)) (.spT (.lf 33897735 33897735) (.lf 36193718 36539354))) (.lf 46271336 46271336)) (.spT (.spC (.spT (.lf 33879996 33879996) (.lf 36176054 36521768)) (.spT (.lf 33862460 33862460) (.lf 36158390 36504104))) (.lf 46241365 46241365))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33845125 33845125) (.lf 36140665 36486310)) (.spT (.lf 33827989 33827989) (.lf 36123009 36468655))) (.lf 46212353 46212353)) (.spT (.spC (.spT (.lf 33811052 33811052) (.lf 36105388 36451112)) (.spT (.lf 33794310 33794310) (.lf 36087750 36433474))) (.lf 46184285 46184285))) (.spC (.spT (.spC (.spT (.lf 33777763 33777763) (.lf 36087750 36433513)) (.spT (.lf 33761410 33761410) (.lf 36070120 36415884))) (.lf 46157147 46157147)) (.spT (.spC (.spT (.lf 33745247 33745247) (.lf 36052517 36395936)) (.spT (.lf 33729275 33729275) (.lf 36034896 36378315))) (.lf 46130923 46130923)))) (.spC (.spC (.spT (.spC (.spT (.lf 33713492 33713492) (.lf 36025323 36371194)) (.spT (.lf 33697895 33697895) (.lf 36007759 36353629))) (.lf 46105600 46105600)) (.spT (.spC (.spT (.lf 33682484 33682484) (.lf 35990177 36338495)) (.spT (.lf 33667258 33667258) (.lf 35972621 36320939))) (.lf 46081163 46081163))) (.spC (.spT (.spC (.spT (.lf 33652214 33652214) (.lf 35955047 36303394)) (.spT (.lf 33637351 33637351) (.lf 35955047 36285846))) (.lf 46057599 46057599)) (.spT (.spC (.spT (.lf 33622669 33622669) (.lf 35937500 36281041)) (.spT (.lf 33608165 33608165) (.lf 35919961 36263502))) (.lf 46034896 46034896)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33593838 33593838) (.lf 35902933 36251168)) (.spT (.lf 33579687 33579687) (.lf 35902933 36233646))) (.lf 46013039 46013039)) (.spT (.spC (.spT (.lf 33565710 33565710) (.lf 35885402 36211325)) (.spT (.lf 33551907 33551907) (.lf 35867888 36211325))) (.lf 45992017 45992017))) (.spC (.spT (.spC (.spT (.lf 33538276 33538276) (.lf 35850392 36193859)) (.spT (.lf 33524815 33524815) (.lf 35850392 36176354))) (.lf 45971817 45971817)) (.spT (.spC (.spT (.lf 33511523 33511523) (.lf 35832895 36158897)) (.spT (.lf 33498400 33498400) (.lf 35815399 36158897))) (.lf 45952427 45952427)))) (.spC (.spC (.spT (.spC (.spT (.lf 33485444 33485444) (.lf 35815416 36141446)) (.spT (.lf 33472653 33472653) (.lf 35797928 36123958))) (.lf 45933835 45933835)) (.spT (.spC (.spT (.lf 33460026 33460026) (.lf 35780457 36106526)) (.spT (.lf 33447563 33447563) (.lf 35780457 36106526))) (.lf 45916030 45916030))) (.spC (.spT (.spC (.spT (.lf 33435261 33435261) (.lf 35758152 36086677)) (.spT (.lf 33423121 33423121) (.lf 35758152 36086677))) (.lf 45899000 45899000)) (.spT (.spC (.spT (.lf 33411140 33411140) (.lf 35740692 36069245)) (.spT (.lf 33399318 33399318) (.lf 35723249 36051802))) (.lf 45882734 45882734))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33387653 33387653) (.lf 35728035 36051816)) (.spT (.lf 33376144 33376144) (.lf 35710582 36034363))) (.lf 45867223 45867223)) (.spT (.spC (.spT (.lf 33364790 33364790) (.lf 35693145 36016956)) (.spT (.lf 33353590 33353590) (.lf 35693145 36016956))) (.lf 45852454 45852454))) (.spC (.spT (.spC (.spT (.lf 33342544 33342544) (.lf 35683453 35994704)) (.spT (.lf 33331649 33331649) (.lf 35666046 35994704))) (.lf 45838418 45838418)) (.spT (.spC (.spT (.lf 33320905 33320905) (.lf 35666038 35977325)) (.spT (.lf 33310310 33310310) (.lf 35648640 35977325))) (.lf 45825105 45825105)))) (.spC (.spC (.spT (.spC (.spT (.lf 33299864 33299864) (.lf 35648640 35959963)) (.spT (.lf 33289566 33289566) (.lf 35631250 35942574))) (.lf 45812505 45812505)) (.spT (.spC (.spT (.lf 33279415 33279415) (.lf 35631233 35942593)) (.spT (.lf 33269409 33269409) (.lf 35613852 35925212))) (.lf 45800608 45800608))) (.spC (.spT (.spC (.spT (.lf 33259548 33259548) (.lf 35613844 35925240)) (.spT (.lf 33249830 33249830) (.lf 35596471 35907867))) (.lf 45789405 45789405)) (.spT (.spC (.spT (.lf 33240255 33240255) (.lf 35596471 35902992)) (.spT (.lf 33230822 33230822) (.lf 35579098 35885619))) (.lf 45778887 45778887)))))) = true) :=
  ⟨c4_B0a_sub_149, c4_B0a_sub_150⟩
