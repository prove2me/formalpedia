-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:15.502651+00:00
-- url     : https://prove2.me/submissions/fac38d4e-4809-4488-89bc-cd65eeddbd78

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_61_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12279734 18048487) (.lf 14420238 21202914)) (.spT (.lf 12267635 18008974) (.lf 14406031 21160293))) (.lf 18621570 27384153)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12249674 17988564) (.lf 14384938 21135270)) (.spT (.lf 12249674 17960192) (.lf 14384938 21106897))) (.lf 18594306 27293272)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12237700 17925043) (.lf 14370877 21068673)) (.spT (.lf 12213562 17874554) (.lf 14342532 21011983))) (.lf 18576130 27220655)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12210930 17847165) (.lf 14339441 20983918)) (.spT (.lf 12193026 17809713) (.lf 14318416 20941867))) (.lf 18558007 27148163)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p4 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12181124 17777220) (.lf 14304440 20906317)) (.spT (.lf 12169205 17794115) (.lf 14290443 20864327))) (.lf 18530822 27075529)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p5 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12169235 17769768) (.lf 14290477 20839988)) (.spT (.lf 12145420 17733828) (.lf 14262512 20798039))) (.lf 18512734 27003178)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p6 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12134600 17700848) (.lf 14249806 20762330)) (.spT (.lf 12122831 17648370) (.lf 14235985 20734687))) (.lf 18485625 26930880)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p7 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12110998 17626842) (.lf 14222089 20682368)) (.spT (.lf 12071489 17574442) (.lf 14208281 20654753))) (.lf 18467581 26858706)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p8 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12065683 17526920) (.lf 14201448 20633487)) (.spT (.lf 12053969 17488573) (.lf 14187660 20592124))) (.lf 18440778 26787073)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p9 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12042203 17480882) (.lf 14173812 20553720)) (.spT (.lf 12030500 17428663) (.lf 14160037 20526171))) (.lf 18422779 26715074)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p10 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11996961 17393935) (.lf 14153096 20489925)) (.spT (.lf 11979464 17364048) (.lf 14132455 20455522))) (.lf 18404796 26652145)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p11 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11973617 17340792) (.lf 14125558 20430757)) (.spT (.lf 11961959 17302538) (.lf 14111804 20389495))) (.lf 18395814 26589268)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p12 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11944447 17285546) (.lf 14091145 20367984)) (.spT (.lf 11944447 17244344) (.lf 14091145 20326782))) (.lf 18368885 26517479)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p13 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11932789 17204362) (.lf 14077391 20283792)) (.spT (.lf 11921158 17179922) (.lf 14063671 20256350))) (.lf 18350955 26454726)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p14 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11921141 17141689) (.lf 14063650 20245581)) (.spT (.lf 11903713 17105105) (.lf 14043090 20204459))) (.lf 18333043 26383077)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_61_p15 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11886290 17094123) (.lf 14022535 20161553)) (.spT (.lf 11880486 17068233) (.lf 14015688 20134165))) (.lf 18315148 26320446)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_61 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12279734 18048487) (.lf 14420238 21202914)) (.spT (.lf 12267635 18008974) (.lf 14406031 21160293))) (.lf 18621570 27384153)) (.spT (.spC (.spT (.lf 12249674 17988564) (.lf 14384938 21135270)) (.spT (.lf 12249674 17960192) (.lf 14384938 21106897))) (.lf 18594306 27293272))) (.spC (.spT (.spC (.spT (.lf 12237700 17925043) (.lf 14370877 21068673)) (.spT (.lf 12213562 17874554) (.lf 14342532 21011983))) (.lf 18576130 27220655)) (.spT (.spC (.spT (.lf 12210930 17847165) (.lf 14339441 20983918)) (.spT (.lf 12193026 17809713) (.lf 14318416 20941867))) (.lf 18558007 27148163)))) (.spC (.spC (.spT (.spC (.spT (.lf 12181124 17777220) (.lf 14304440 20906317)) (.spT (.lf 12169205 17794115) (.lf 14290443 20864327))) (.lf 18530822 27075529)) (.spT (.spC (.spT (.lf 12169235 17769768) (.lf 14290477 20839988)) (.spT (.lf 12145420 17733828) (.lf 14262512 20798039))) (.lf 18512734 27003178))) (.spC (.spT (.spC (.spT (.lf 12134600 17700848) (.lf 14249806 20762330)) (.spT (.lf 12122831 17648370) (.lf 14235985 20734687))) (.lf 18485625 26930880)) (.spT (.spC (.spT (.lf 12110998 17626842) (.lf 14222089 20682368)) (.spT (.lf 12071489 17574442) (.lf 14208281 20654753))) (.lf 18467581 26858706))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12065683 17526920) (.lf 14201448 20633487)) (.spT (.lf 12053969 17488573) (.lf 14187660 20592124))) (.lf 18440778 26787073)) (.spT (.spC (.spT (.lf 12042203 17480882) (.lf 14173812 20553720)) (.spT (.lf 12030500 17428663) (.lf 14160037 20526171))) (.lf 18422779 26715074))) (.spC (.spT (.spC (.spT (.lf 11996961 17393935) (.lf 14153096 20489925)) (.spT (.lf 11979464 17364048) (.lf 14132455 20455522))) (.lf 18404796 26652145)) (.spT (.spC (.spT (.lf 11973617 17340792) (.lf 14125558 20430757)) (.spT (.lf 11961959 17302538) (.lf 14111804 20389495))) (.lf 18395814 26589268)))) (.spC (.spC (.spT (.spC (.spT (.lf 11944447 17285546) (.lf 14091145 20367984)) (.spT (.lf 11944447 17244344) (.lf 14091145 20326782))) (.lf 18368885 26517479)) (.spT (.spC (.spT (.lf 11932789 17204362) (.lf 14077391 20283792)) (.spT (.lf 11921158 17179922) (.lf 14063671 20256350))) (.lf 18350955 26454726))) (.spC (.spT (.spC (.spT (.lf 11921141 17141689) (.lf 14063650 20245581)) (.spT (.lf 11903713 17105105) (.lf 14043090 20204459))) (.lf 18333043 26383077)) (.spT (.spC (.spT (.lf 11886290 17094123) (.lf 14022535 20161553)) (.spT (.lf 11880486 17068233) (.lf 14015688 20134165))) (.lf 18315148 26320446)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p0 c4_B11_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p2 c4_B11_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p4 c4_B11_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p6 c4_B11_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p8 c4_B11_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p10 c4_B11_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p12 c4_B11_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B11_sub_61_p14 c4_B11_sub_61_p15))))

private theorem c4_B11_sub_62_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11868889 17018122) (.lf 14002007 20108408)) (.spT (.lf 11863094 16985446) (.lf 13995171 20074224))) (.lf 18288336 26258286)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11835759 16960124) (.lf 13995171 20048902)) (.spT (.lf 11839924 16925156) (.lf 13967836 20007901))) (.lf 18279406 26195777)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11812660 16896060) (.lf 13967856 19978809)) (.spT (.lf 11801113 16871765) (.lf 13954202 19951502))) (.lf 22541618 32410750)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11762366 16832112) (.lf 13940582 19936070)) (.spT (.lf 11762366 16804831) (.lf 13940582 19908789))) (.lf 22519616 32342236)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p4 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11745116 16786159) (.lf 13920138 19858377)) (.spT (.lf 11760774 16761900) (.lf 13906504 19831109))) (.lf 22508614 32285750)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p5 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11749300 16735906) (.lf 13892937 19802120)) (.spT (.lf 11722165 16681530) (.lf 13892937 19774879))) (.lf 22486655 32217369)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p6 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11710726 16655603) (.lf 13879379 19745933)) (.spT (.lf 11699245 16631418) (.lf 13865772 19718719))) (.lf 22464711 32149067)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p7 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11682060 16612876) (.lf 13845404 19695641)) (.spT (.lf 11682060 16585674) (.lf 13845404 19668440))) (.lf 22453747 32092721)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p8 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11670735 16541712) (.lf 13831982 19621489)) (.spT (.lf 11670735 16541712) (.lf 13831982 19621489))) (.lf 22431980 32033725)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p9 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11659343 16515800) (.lf 13818481 19592572)) (.spT (.lf 11659343 16488652) (.lf 13818481 19565423))) (.lf 22410084 31965544)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p10 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11630763 16446060) (.lf 13784608 19515290)) (.spT (.lf 11630763 16432493) (.lf 13784608 19501722))) (.lf 22399158 31909365)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p11 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11619405 16401907) (.lf 13771147 19468139)) (.spT (.lf 11565612 16374799) (.lf 13771147 19441031))) (.lf 22377284 31850111)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p12 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11559948 16353224) (.lf 13764403 19417954)) (.spT (.lf 11548570 16275430) (.lf 13750855 19390859))) (.lf 22366325 31793862)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p13 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11548664 16255442) (.lf 13750968 19370895)) (.spT (.lf 11525931 16234506) (.lf 13723899 19343827))) (.lf 22485915 31734724)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p14 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11526453 16250829) (.lf 13724520 19306679)) (.spT (.lf 11515207 16173472) (.lf 13711131 19279900))) (.lf 22474946 31678694)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_62_p15 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11509587 16155514) (.lf 13704439 19260426)) (.spT (.lf 11503967 16130264) (.lf 13697747 19233660))) (.lf 22463977 31622678)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_62 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11868889 17018122) (.lf 14002007 20108408)) (.spT (.lf 11863094 16985446) (.lf 13995171 20074224))) (.lf 18288336 26258286)) (.spT (.spC (.spT (.lf 11835759 16960124) (.lf 13995171 20048902)) (.spT (.lf 11839924 16925156) (.lf 13967836 20007901))) (.lf 18279406 26195777))) (.spC (.spT (.spC (.spT (.lf 11812660 16896060) (.lf 13967856 19978809)) (.spT (.lf 11801113 16871765) (.lf 13954202 19951502))) (.lf 22541618 32410750)) (.spT (.spC (.spT (.lf 11762366 16832112) (.lf 13940582 19936070)) (.spT (.lf 11762366 16804831) (.lf 13940582 19908789))) (.lf 22519616 32342236)))) (.spC (.spC (.spT (.spC (.spT (.lf 11745116 16786159) (.lf 13920138 19858377)) (.spT (.lf 11760774 16761900) (.lf 13906504 19831109))) (.lf 22508614 32285750)) (.spT (.spC (.spT (.lf 11749300 16735906) (.lf 13892937 19802120)) (.spT (.lf 11722165 16681530) (.lf 13892937 19774879))) (.lf 22486655 32217369))) (.spC (.spT (.spC (.spT (.lf 11710726 16655603) (.lf 13879379 19745933)) (.spT (.lf 11699245 16631418) (.lf 13865772 19718719))) (.lf 22464711 32149067)) (.spT (.spC (.spT (.lf 11682060 16612876) (.lf 13845404 19695641)) (.spT (.lf 11682060 16585674) (.lf 13845404 19668440))) (.lf 22453747 32092721))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11670735 16541712) (.lf 13831982 19621489)) (.spT (.lf 11670735 16541712) (.lf 13831982 19621489))) (.lf 22431980 32033725)) (.spT (.spC (.spT (.lf 11659343 16515800) (.lf 13818481 19592572)) (.spT (.lf 11659343 16488652) (.lf 13818481 19565423))) (.lf 22410084 31965544))) (.spC (.spT (.spC (.spT (.lf 11630763 16446060) (.lf 13784608 19515290)) (.spT (.lf 11630763 16432493) (.lf 13784608 19501722))) (.lf 22399158 31909365)) (.spT (.spC (.spT (.lf 11619405 16401907) (.lf 13771147 19468139)) (.spT (.lf 11565612 16374799) (.lf 13771147 19441031))) (.lf 22377284 31850111)))) (.spC (.spC (.spT (.spC (.spT (.lf 11559948 16353224) (.lf 13764403 19417954)) (.spT (.lf 11548570 16275430) (.lf 13750855 19390859))) (.lf 22366325 31793862)) (.spT (.spC (.spT (.lf 11548664 16255442) (.lf 13750968 19370895)) (.spT (.lf 11525931 16234506) (.lf 13723899 19343827))) (.lf 22485915 31734724))) (.spC (.spT (.spC (.spT (.lf 11526453 16250829) (.lf 13724520 19306679)) (.spT (.lf 11515207 16173472) (.lf 13711131 19279900))) (.lf 22474946 31678694)) (.spT (.spC (.spT (.lf 11509587 16155514) (.lf 13704439 19260426)) (.spT (.lf 11503967 16130264) (.lf 13697747 19233660))) (.lf 22463977 31622678)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p0 c4_B11_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p2 c4_B11_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p4 c4_B11_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p6 c4_B11_sub_62_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p8 c4_B11_sub_62_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p10 c4_B11_sub_62_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p12 c4_B11_sub_62_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B11_sub_62_p14 c4_B11_sub_62_p15))))

private theorem c4_B11_sub_63_p0 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36014992 55772567) (.lf 36014992 55772567)) (.spC (.lf 35892134 55175828) (.lf 35892134 55175828))) (.spC (.spC (.lf 35769890 54616990) (.lf 35769890 54616990)) (.spC (.lf 35700095 54128426) (.lf 35700095 54128426)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p1 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35596216 53644741) (.lf 35596216 53644741)) (.spC (.lf 35526692 53192836) (.lf 35526692 53192836))) (.spC (.spC (.lf 35526692 52776506) (.lf 35526692 52776506)) (.spC (.lf 35457439 52395615) (.lf 35457439 52395615)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p2 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35457811 52053163) (.lf 35457811 52053163)) (.spC (.lf 35423218 51707233) (.lf 35423218 51707233))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p3 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35423209 51395964) (.lf 35423209 51326778)) (.spC (.spC (.lf 35440514 51188305) (.lf 35440514 51188305)) (.spC (.lf 35440514 51032560) (.lf 35440514 51032560)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p4 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35457811 50911223) (.spT (.lf 31164091 44643777) (.lf 35457811 50876596))) (.spC (.spT (.lf 31164091 44574524) (.lf 35457811 50807342)) (.spT (.lf 31164091 44505270) (.lf 35457811 50738089)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p5 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31179293 44571627) (.lf 35475107 50668911)) (.spT (.lf 31179293 44519662) (.lf 35475107 50616946))) (.spC (.spT (.lf 31194525 44378024) (.lf 35492437 50547608)) (.spT (.lf 31194525 44326033) (.lf 35492437 50495617)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p6 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31209772 44253738) (.lf 35509785 50426338)) (.spT (.lf 31209772 44201722) (.lf 35509785 50374321))) (.spC (.spT (.lf 31225011 44146709) (.lf 35527123 50322322)) (.spT (.lf 31155622 44077320) (.lf 35527123 50252933)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_63_p7 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31170827 44022315) (.lf 35544462 50200942)) (.spT (.lf 31186047 43967231) (.lf 35561818 50148875))) (.spC (.spT (.lf 31186047 43915130) (.lf 35561818 50096774)) (.spT (.lf 31201282 43859992) (.lf 35579191 50044656)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_63 :
    evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36014992 55772567) (.lf 36014992 55772567)) (.spC (.lf 35892134 55175828) (.lf 35892134 55175828))) (.spC (.spC (.lf 35769890 54616990) (.lf 35769890 54616990)) (.spC (.lf 35700095 54128426) (.lf 35700095 54128426)))) (.spC (.spC (.spC (.lf 35596216 53644741) (.lf 35596216 53644741)) (.spC (.lf 35526692 53192836) (.lf 35526692 53192836))) (.spC (.spC (.lf 35526692 52776506) (.lf 35526692 52776506)) (.spC (.lf 35457439 52395615) (.lf 35457439 52395615))))) (.spC (.spC (.spC (.spC (.lf 35457811 52053163) (.lf 35457811 52053163)) (.spC (.lf 35423218 51707233) (.lf 35423218 51707233))) (.spC (.spC (.lf 35423209 51395964) (.lf 35423209 51326778)) (.spC (.spC (.lf 35440514 51188305) (.lf 35440514 51188305)) (.spC (.lf 35440514 51032560) (.lf 35440514 51032560))))) (.spC (.spC (.spC (.spC (.lf 35457811 50911223) (.spT (.lf 31164091 44643777) (.lf 35457811 50876596))) (.spC (.spT (.lf 31164091 44574524) (.lf 35457811 50807342)) (.spT (.lf 31164091 44505270) (.lf 35457811 50738089)))) (.spC (.spC (.spT (.lf 31179293 44571627) (.lf 35475107 50668911)) (.spT (.lf 31179293 44519662) (.lf 35475107 50616946))) (.spC (.spT (.lf 31194525 44378024) (.lf 35492437 50547608)) (.spT (.lf 31194525 44326033) (.lf 35492437 50495617))))) (.spC (.spC (.spC (.spT (.lf 31209772 44253738) (.lf 35509785 50426338)) (.spT (.lf 31209772 44201722) (.lf 35509785 50374321))) (.spC (.spT (.lf 31225011 44146709) (.lf 35527123 50322322)) (.spT (.lf 31155622 44077320) (.lf 35527123 50252933)))) (.spC (.spC (.spT (.lf 31170827 44022315) (.lf 35544462 50200942)) (.spT (.lf 31186047 43967231) (.lf 35561818 50148875))) (.spC (.spT (.lf 31186047 43915130) (.lf 35561818 50096774)) (.spT (.lf 31201282 43859992) (.lf 35579191 50044656)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B11_sub_63_p0 c4_B11_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B11_sub_63_p2 c4_B11_sub_63_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B11_sub_63_p4 c4_B11_sub_63_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B11_sub_63_p6 c4_B11_sub_63_p7))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12279734 18048487) (.lf 14420238 21202914)) (.spT (.lf 12267635 18008974) (.lf 14406031 21160293))) (.lf 18621570 27384153)) (.spT (.spC (.spT (.lf 12249674 17988564) (.lf 14384938 21135270)) (.spT (.lf 12249674 17960192) (.lf 14384938 21106897))) (.lf 18594306 27293272))) (.spC (.spT (.spC (.spT (.lf 12237700 17925043) (.lf 14370877 21068673)) (.spT (.lf 12213562 17874554) (.lf 14342532 21011983))) (.lf 18576130 27220655)) (.spT (.spC (.spT (.lf 12210930 17847165) (.lf 14339441 20983918)) (.spT (.lf 12193026 17809713) (.lf 14318416 20941867))) (.lf 18558007 27148163)))) (.spC (.spC (.spT (.spC (.spT (.lf 12181124 17777220) (.lf 14304440 20906317)) (.spT (.lf 12169205 17794115) (.lf 14290443 20864327))) (.lf 18530822 27075529)) (.spT (.spC (.spT (.lf 12169235 17769768) (.lf 14290477 20839988)) (.spT (.lf 12145420 17733828) (.lf 14262512 20798039))) (.lf 18512734 27003178))) (.spC (.spT (.spC (.spT (.lf 12134600 17700848) (.lf 14249806 20762330)) (.spT (.lf 12122831 17648370) (.lf 14235985 20734687))) (.lf 18485625 26930880)) (.spT (.spC (.spT (.lf 12110998 17626842) (.lf 14222089 20682368)) (.spT (.lf 12071489 17574442) (.lf 14208281 20654753))) (.lf 18467581 26858706))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12065683 17526920) (.lf 14201448 20633487)) (.spT (.lf 12053969 17488573) (.lf 14187660 20592124))) (.lf 18440778 26787073)) (.spT (.spC (.spT (.lf 12042203 17480882) (.lf 14173812 20553720)) (.spT (.lf 12030500 17428663) (.lf 14160037 20526171))) (.lf 18422779 26715074))) (.spC (.spT (.spC (.spT (.lf 11996961 17393935) (.lf 14153096 20489925)) (.spT (.lf 11979464 17364048) (.lf 14132455 20455522))) (.lf 18404796 26652145)) (.spT (.spC (.spT (.lf 11973617 17340792) (.lf 14125558 20430757)) (.spT (.lf 11961959 17302538) (.lf 14111804 20389495))) (.lf 18395814 26589268)))) (.spC (.spC (.spT (.spC (.spT (.lf 11944447 17285546) (.lf 14091145 20367984)) (.spT (.lf 11944447 17244344) (.lf 14091145 20326782))) (.lf 18368885 26517479)) (.spT (.spC (.spT (.lf 11932789 17204362) (.lf 14077391 20283792)) (.spT (.lf 11921158 17179922) (.lf 14063671 20256350))) (.lf 18350955 26454726))) (.spC (.spT (.spC (.spT (.lf 11921141 17141689) (.lf 14063650 20245581)) (.spT (.lf 11903713 17105105) (.lf 14043090 20204459))) (.lf 18333043 26383077)) (.spT (.spC (.spT (.lf 11886290 17094123) (.lf 14022535 20161553)) (.spT (.lf 11880486 17068233) (.lf 14015688 20134165))) (.lf 18315148 26320446)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11868889 17018122) (.lf 14002007 20108408)) (.spT (.lf 11863094 16985446) (.lf 13995171 20074224))) (.lf 18288336 26258286)) (.spT (.spC (.spT (.lf 11835759 16960124) (.lf 13995171 20048902)) (.spT (.lf 11839924 16925156) (.lf 13967836 20007901))) (.lf 18279406 26195777))) (.spC (.spT (.spC (.spT (.lf 11812660 16896060) (.lf 13967856 19978809)) (.spT (.lf 11801113 16871765) (.lf 13954202 19951502))) (.lf 22541618 32410750)) (.spT (.spC (.spT (.lf 11762366 16832112) (.lf 13940582 19936070)) (.spT (.lf 11762366 16804831) (.lf 13940582 19908789))) (.lf 22519616 32342236)))) (.spC (.spC (.spT (.spC (.spT (.lf 11745116 16786159) (.lf 13920138 19858377)) (.spT (.lf 11760774 16761900) (.lf 13906504 19831109))) (.lf 22508614 32285750)) (.spT (.spC (.spT (.lf 11749300 16735906) (.lf 13892937 19802120)) (.spT (.lf 11722165 16681530) (.lf 13892937 19774879))) (.lf 22486655 32217369))) (.spC (.spT (.spC (.spT (.lf 11710726 16655603) (.lf 13879379 19745933)) (.spT (.lf 11699245 16631418) (.lf 13865772 19718719))) (.lf 22464711 32149067)) (.spT (.spC (.spT (.lf 11682060 16612876) (.lf 13845404 19695641)) (.spT (.lf 11682060 16585674) (.lf 13845404 19668440))) (.lf 22453747 32092721))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11670735 16541712) (.lf 13831982 19621489)) (.spT (.lf 11670735 16541712) (.lf 13831982 19621489))) (.lf 22431980 32033725)) (.spT (.spC (.spT (.lf 11659343 16515800) (.lf 13818481 19592572)) (.spT (.lf 11659343 16488652) (.lf 13818481 19565423))) (.lf 22410084 31965544))) (.spC (.spT (.spC (.spT (.lf 11630763 16446060) (.lf 13784608 19515290)) (.spT (.lf 11630763 16432493) (.lf 13784608 19501722))) (.lf 22399158 31909365)) (.spT (.spC (.spT (.lf 11619405 16401907) (.lf 13771147 19468139)) (.spT (.lf 11565612 16374799) (.lf 13771147 19441031))) (.lf 22377284 31850111)))) (.spC (.spC (.spT (.spC (.spT (.lf 11559948 16353224) (.lf 13764403 19417954)) (.spT (.lf 11548570 16275430) (.lf 13750855 19390859))) (.lf 22366325 31793862)) (.spT (.spC (.spT (.lf 11548664 16255442) (.lf 13750968 19370895)) (.spT (.lf 11525931 16234506) (.lf 13723899 19343827))) (.lf 22485915 31734724))) (.spC (.spT (.spC (.spT (.lf 11526453 16250829) (.lf 13724520 19306679)) (.spT (.lf 11515207 16173472) (.lf 13711131 19279900))) (.lf 22474946 31678694)) (.spT (.spC (.spT (.lf 11509587 16155514) (.lf 13704439 19260426)) (.spT (.lf 11503967 16130264) (.lf 13697747 19233660))) (.lf 22463977 31622678)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36014992 55772567) (.lf 36014992 55772567)) (.spC (.lf 35892134 55175828) (.lf 35892134 55175828))) (.spC (.spC (.lf 35769890 54616990) (.lf 35769890 54616990)) (.spC (.lf 35700095 54128426) (.lf 35700095 54128426)))) (.spC (.spC (.spC (.lf 35596216 53644741) (.lf 35596216 53644741)) (.spC (.lf 35526692 53192836) (.lf 35526692 53192836))) (.spC (.spC (.lf 35526692 52776506) (.lf 35526692 52776506)) (.spC (.lf 35457439 52395615) (.lf 35457439 52395615))))) (.spC (.spC (.spC (.spC (.lf 35457811 52053163) (.lf 35457811 52053163)) (.spC (.lf 35423218 51707233) (.lf 35423218 51707233))) (.spC (.spC (.lf 35423209 51395964) (.lf 35423209 51326778)) (.spC (.spC (.lf 35440514 51188305) (.lf 35440514 51188305)) (.spC (.lf 35440514 51032560) (.lf 35440514 51032560))))) (.spC (.spC (.spC (.spC (.lf 35457811 50911223) (.spT (.lf 31164091 44643777) (.lf 35457811 50876596))) (.spC (.spT (.lf 31164091 44574524) (.lf 35457811 50807342)) (.spT (.lf 31164091 44505270) (.lf 35457811 50738089)))) (.spC (.spC (.spT (.lf 31179293 44571627) (.lf 35475107 50668911)) (.spT (.lf 31179293 44519662) (.lf 35475107 50616946))) (.spC (.spT (.lf 31194525 44378024) (.lf 35492437 50547608)) (.spT (.lf 31194525 44326033) (.lf 35492437 50495617))))) (.spC (.spC (.spC (.spT (.lf 31209772 44253738) (.lf 35509785 50426338)) (.spT (.lf 31209772 44201722) (.lf 35509785 50374321))) (.spC (.spT (.lf 31225011 44146709) (.lf 35527123 50322322)) (.spT (.lf 31155622 44077320) (.lf 35527123 50252933)))) (.spC (.spC (.spT (.lf 31170827 44022315) (.lf 35544462 50200942)) (.spT (.lf 31186047 43967231) (.lf 35561818 50148875))) (.spC (.spT (.lf 31186047 43915130) (.lf 35561818 50096774)) (.spT (.lf 31201282 43859992) (.lf 35579191 50044656)))))))) = true) :=
  ⟨c4_B11_sub_61, c4_B11_sub_62, c4_B11_sub_63⟩
