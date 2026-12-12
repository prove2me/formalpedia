-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P09_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:12.255915+00:00
-- url     : https://prove2.me/submissions/4451b172-59ae-488c-8d03-8561ebab7494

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

private theorem c4_B0b_sub_140_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34305227 34305227) (.lf 36448633 37086235)) (.spT (.lf 34284599 34284599) (.lf 36430853 37068455))) (.lf 46686772 46686772)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34264199 34264199) (.lf 36413073 37048329)) (.spT (.lf 34244024 34244024) (.lf 36395302 37030558))) (.lf 46650537 46650537)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34224072 34224072) (.lf 36377539 37012911)) (.spT (.lf 34204341 34204341) (.lf 36359785 36995157))) (.lf 46615366 46615366)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34184829 34184829) (.lf 36342032 36977499)) (.spT (.lf 34165535 34165535) (.lf 36324295 36959763))) (.lf 46581241 46581241)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34146457 34146457) (.lf 36306498 36942033)) (.spT (.lf 34127593 34127593) (.lf 36306498 36924306))) (.lf 46548144 46548144)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34108941 34108941) (.lf 36271060 36888981)) (.spT (.lf 34090500 34090500) (.lf 36253349 36871270))) (.lf 46516060 46516060)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34072267 34072267) (.lf 36235673 36853697)) (.spT (.lf 34054241 34054241) (.lf 36217980 36836004))) (.lf 46484971 46484971)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34036420 34036420) (.lf 36200296 36815974)) (.spT (.lf 34018803 34018803) (.lf 36182611 36815974))) (.lf 46454862 46454862)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34001388 34001388) (.lf 36165004 36780739)) (.spT (.lf 33984174 33984174) (.lf 36165004 36763071))) (.lf 46425716 46425716)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33967158 33967158) (.lf 36129686 36753574)) (.spT (.lf 33950339 33950339) (.lf 36129686 36735915))) (.lf 46397519 46397519)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33933716 33933716) (.lf 36094438 36718413)) (.spT (.lf 33917286 33917286) (.lf 36094438 36700772))) (.lf 46370255 46370255)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33901050 33901050) (.lf 36067196 36683161)) (.spT (.lf 33885004 33885004) (.lf 36067196 36665567))) (.lf 46343910 46343910)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p12 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33869147 33869147) (.lf 36049567 36645553)) (.spT (.lf 33853479 33853479) (.lf 36031982 36627968))) (.lf 46318470 46318470)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p13 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33837997 33837997) (.lf 36031974 36628007)) (.spT (.lf 33822700 33822700) (.lf 36014397 36610430))) (.lf 46293920 46293920)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p14 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33807587 33807587) (.lf 36001642 36592961)) (.spT (.lf 33792655 33792655) (.lf 35984063 36575382))) (.lf 46270248 46270248)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_140_p15 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33777905 33777905) (.lf 35961676 36557862)) (.spT (.lf 33763334 33763334) (.lf 35961676 36540311))) (.lf 46247440 46247440)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_140 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34305227 34305227) (.lf 36448633 37086235)) (.spT (.lf 34284599 34284599) (.lf 36430853 37068455))) (.lf 46686772 46686772)) (.spT (.spC (.spT (.lf 34264199 34264199) (.lf 36413073 37048329)) (.spT (.lf 34244024 34244024) (.lf 36395302 37030558))) (.lf 46650537 46650537))) (.spC (.spT (.spC (.spT (.lf 34224072 34224072) (.lf 36377539 37012911)) (.spT (.lf 34204341 34204341) (.lf 36359785 36995157))) (.lf 46615366 46615366)) (.spT (.spC (.spT (.lf 34184829 34184829) (.lf 36342032 36977499)) (.spT (.lf 34165535 34165535) (.lf 36324295 36959763))) (.lf 46581241 46581241)))) (.spC (.spC (.spT (.spC (.spT (.lf 34146457 34146457) (.lf 36306498 36942033)) (.spT (.lf 34127593 34127593) (.lf 36306498 36924306))) (.lf 46548144 46548144)) (.spT (.spC (.spT (.lf 34108941 34108941) (.lf 36271060 36888981)) (.spT (.lf 34090500 34090500) (.lf 36253349 36871270))) (.lf 46516060 46516060))) (.spC (.spT (.spC (.spT (.lf 34072267 34072267) (.lf 36235673 36853697)) (.spT (.lf 34054241 34054241) (.lf 36217980 36836004))) (.lf 46484971 46484971)) (.spT (.spC (.spT (.lf 34036420 34036420) (.lf 36200296 36815974)) (.spT (.lf 34018803 34018803) (.lf 36182611 36815974))) (.lf 46454862 46454862))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34001388 34001388) (.lf 36165004 36780739)) (.spT (.lf 33984174 33984174) (.lf 36165004 36763071))) (.lf 46425716 46425716)) (.spT (.spC (.spT (.lf 33967158 33967158) (.lf 36129686 36753574)) (.spT (.lf 33950339 33950339) (.lf 36129686 36735915))) (.lf 46397519 46397519))) (.spC (.spT (.spC (.spT (.lf 33933716 33933716) (.lf 36094438 36718413)) (.spT (.lf 33917286 33917286) (.lf 36094438 36700772))) (.lf 46370255 46370255)) (.spT (.spC (.spT (.lf 33901050 33901050) (.lf 36067196 36683161)) (.spT (.lf 33885004 33885004) (.lf 36067196 36665567))) (.lf 46343910 46343910)))) (.spC (.spC (.spT (.spC (.spT (.lf 33869147 33869147) (.lf 36049567 36645553)) (.spT (.lf 33853479 33853479) (.lf 36031982 36627968))) (.lf 46318470 46318470)) (.spT (.spC (.spT (.lf 33837997 33837997) (.lf 36031974 36628007)) (.spT (.lf 33822700 33822700) (.lf 36014397 36610430))) (.lf 46293920 46293920))) (.spC (.spT (.spC (.spT (.lf 33807587 33807587) (.lf 36001642 36592961)) (.spT (.lf 33792655 33792655) (.lf 35984063 36575382))) (.lf 46270248 46270248)) (.spT (.spC (.spT (.lf 33777905 33777905) (.lf 35961676 36557862)) (.spT (.lf 33763334 33763334) (.lf 35961676 36540311))) (.lf 46247440 46247440)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p0 c4_B0b_sub_140_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p2 c4_B0b_sub_140_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p4 c4_B0b_sub_140_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p6 c4_B0b_sub_140_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p8 c4_B0b_sub_140_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p10 c4_B0b_sub_140_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p12 c4_B0b_sub_140_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B0b_sub_140_p14 c4_B0b_sub_140_p15))))

private theorem c4_B0b_sub_141_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33748941 33748941) (.lf 35944568 36540605)) (.spT (.lf 33734725 33734725) (.lf 35927026 36523062))) (.lf 46225482 46225482)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33720684 33720684) (.lf 35909492 36500744)) (.spT (.lf 33706817 33706817) (.lf 35909492 36483210))) (.lf 46204363 46204363)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33693122 33693122) (.lf 35891958 36468159)) (.spT (.lf 33679599 33679599) (.lf 35874432 36468159))) (.lf 46184070 46184070)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33666247 33666247) (.lf 35874441 36445863)) (.spT (.lf 33653063 33653063) (.lf 35856924 36428346))) (.lf 46164590 46164590)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33640046 33640046) (.lf 35839416 36428386)) (.spT (.lf 33627196 33627196) (.lf 35839416 36410878))) (.lf 46145912 46145912)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33614512 33614512) (.lf 35821925 36393436)) (.spT (.lf 33601991 33601991) (.lf 35804425 36375937))) (.lf 46128025 46128025)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33589633 33589633) (.lf 35799594 36375995)) (.spT (.lf 33577436 33577436) (.lf 35782123 36358523))) (.lf 46110916 46110916)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33565400 33565400) (.lf 35782123 36341107)) (.spT (.lf 33553523 33553523) (.lf 35764659 36341107))) (.lf 46094576 46094576)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33541804 33541804) (.lf 35764719 36318886)) (.spT (.lf 33530242 33530242) (.lf 35747264 36318886))) (.lf 46078992 46078992)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33518836 33518836) (.lf 35747256 36301481)) (.spT (.lf 33507585 33507585) (.lf 35729810 36284035))) (.lf 46064156 46064156)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33496487 33496487) (.lf 35712363 36281600)) (.spT (.lf 33485542 33485542) (.lf 35712363 36264153))) (.lf 46050055 46050055)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33474748 33474748) (.lf 35694934 36264212)) (.spT (.lf 33464104 33464104) (.lf 35694934 36246774))) (.lf 46036680 46036680)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p12 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33453610 33453610) (.lf 35677496 36229386)) (.spT (.lf 33443265 33443265) (.lf 35677496 36229386))) (.lf 46024022 46024022)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p13 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33433066 33433066) (.lf 35660076 36212015)) (.spT (.lf 33423014 33423014) (.lf 35660076 36212015))) (.lf 46012070 46012070)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p14 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33413108 33413108) (.lf 35637811 36192182)) (.spT (.lf 33403345 33403345) (.lf 35637811 36192182))) (.lf 46000815 46000815)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_141_p15 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33393726 33393726) (.lf 35637811 36189780)) (.spT (.lf 33384249 33384249) (.lf 35620418 36172387))) (.lf 45990248 45990248)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_141 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33748941 33748941) (.lf 35944568 36540605)) (.spT (.lf 33734725 33734725) (.lf 35927026 36523062))) (.lf 46225482 46225482)) (.spT (.spC (.spT (.lf 33720684 33720684) (.lf 35909492 36500744)) (.spT (.lf 33706817 33706817) (.lf 35909492 36483210))) (.lf 46204363 46204363))) (.spC (.spT (.spC (.spT (.lf 33693122 33693122) (.lf 35891958 36468159)) (.spT (.lf 33679599 33679599) (.lf 35874432 36468159))) (.lf 46184070 46184070)) (.spT (.spC (.spT (.lf 33666247 33666247) (.lf 35874441 36445863)) (.spT (.lf 33653063 33653063) (.lf 35856924 36428346))) (.lf 46164590 46164590)))) (.spC (.spC (.spT (.spC (.spT (.lf 33640046 33640046) (.lf 35839416 36428386)) (.spT (.lf 33627196 33627196) (.lf 35839416 36410878))) (.lf 46145912 46145912)) (.spT (.spC (.spT (.lf 33614512 33614512) (.lf 35821925 36393436)) (.spT (.lf 33601991 33601991) (.lf 35804425 36375937))) (.lf 46128025 46128025))) (.spC (.spT (.spC (.spT (.lf 33589633 33589633) (.lf 35799594 36375995)) (.spT (.lf 33577436 33577436) (.lf 35782123 36358523))) (.lf 46110916 46110916)) (.spT (.spC (.spT (.lf 33565400 33565400) (.lf 35782123 36341107)) (.spT (.lf 33553523 33553523) (.lf 35764659 36341107))) (.lf 46094576 46094576))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33541804 33541804) (.lf 35764719 36318886)) (.spT (.lf 33530242 33530242) (.lf 35747264 36318886))) (.lf 46078992 46078992)) (.spT (.spC (.spT (.lf 33518836 33518836) (.lf 35747256 36301481)) (.spT (.lf 33507585 33507585) (.lf 35729810 36284035))) (.lf 46064156 46064156))) (.spC (.spT (.spC (.spT (.lf 33496487 33496487) (.lf 35712363 36281600)) (.spT (.lf 33485542 33485542) (.lf 35712363 36264153))) (.lf 46050055 46050055)) (.spT (.spC (.spT (.lf 33474748 33474748) (.lf 35694934 36264212)) (.spT (.lf 33464104 33464104) (.lf 35694934 36246774))) (.lf 46036680 46036680)))) (.spC (.spC (.spT (.spC (.spT (.lf 33453610 33453610) (.lf 35677496 36229386)) (.spT (.lf 33443265 33443265) (.lf 35677496 36229386))) (.lf 46024022 46024022)) (.spT (.spC (.spT (.lf 33433066 33433066) (.lf 35660076 36212015)) (.spT (.lf 33423014 33423014) (.lf 35660076 36212015))) (.lf 46012070 46012070))) (.spC (.spT (.spC (.spT (.lf 33413108 33413108) (.lf 35637811 36192182)) (.spT (.lf 33403345 33403345) (.lf 35637811 36192182))) (.lf 46000815 46000815)) (.spT (.spC (.spT (.lf 33393726 33393726) (.lf 35637811 36189780)) (.spT (.lf 33384249 33384249) (.lf 35620418 36172387))) (.lf 45990248 45990248)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p0 c4_B0b_sub_141_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p2 c4_B0b_sub_141_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p4 c4_B0b_sub_141_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p6 c4_B0b_sub_141_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p8 c4_B0b_sub_141_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p10 c4_B0b_sub_141_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p12 c4_B0b_sub_141_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B0b_sub_141_p14 c4_B0b_sub_141_p15))))

private theorem c4_B0b_sub_142_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58426313 58426313) (.lf 62621551 64082523)) (.spT (.lf 58341014 58341014) (.lf 62529686 63990657))) (.lf 83089088 83089088)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58257928 58257928) (.lf 62461185 63922845)) (.spT (.lf 58177009 58177009) (.lf 62369956 63831616))) (.lf 82913272 82913272)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58098208 58098208) (.lf 62308900 63710576)) (.spT (.lf 58021482 58021482) (.lf 62217893 63649905))) (.lf 82748380 82748380)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57946787 57946787) (.lf 62157089 63584725)) (.spT (.lf 57874081 57874081) (.lf 62096507 63493853))) (.lf 82593955 82593955)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57803321 57803321) (.lf 62005573 63433894)) (.spT (.lf 57734469 57734469) (.lf 61945110 63343198))) (.lf 82449565 82449565)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57667486 57667486) (.lf 61884587 63278469)) (.spT (.lf 57602333 57602333) (.lf 61824241 63218123))) (.lf 82314805 82314805)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57538975 57538975) (.lf 61763925 63128155)) (.spT (.lf 57477375 57477375) (.lf 61703667 63067897))) (.lf 82189291 82189291)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57417500 57417500) (.lf 61673538 63033440)) (.spT (.lf 57359314 57359314) (.lf 61613369 62973271))) (.lf 82072663 82072663)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57302787 57302787) (.lf 61554777 62885238)) (.spT (.lf 57247885 57247885) (.lf 61494724 62825185))) (.lf 81964578 81964578)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57194579 57194579) (.lf 61464697 62790691)) (.spT (.lf 57142837 57142837) (.lf 61404702 62730697))) (.lf 81864715 81864715)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57092631 57092631) (.lf 61344810 62671228)) (.spT (.lf 57043933 57043933) (.lf 61314856 62611321))) (.lf 81772767 81772767)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56996713 56996713) (.lf 61284932 62581697)) (.spT (.lf 56950946 56950946) (.lf 61225083 62551772))) (.lf 81688446 81688446)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p12 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56906606 56906606) (.lf 61194983 62487366)) (.spT (.lf 56863665 56863665) (.lf 61165088 62427576))) (.lf 81611478 81611478)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p13 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56822101 56822101) (.lf 61086331 62378984)) (.spT (.lf 56781887 56781887) (.lf 61086331 62349186))) (.lf 81541603 81541603)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p14 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56743002 56743002) (.lf 61026764 62314894)) (.spT (.lf 56705421 56705421) (.lf 61026764 62285125))) (.lf 81478576 81478576)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_142_p15 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56669121 56669121) (.lf 60967197 62225827)) (.spT (.lf 56634083 56634083) (.lf 60937457 62196087))) (.lf 81422162 81422162)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_142 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58426313 58426313) (.lf 62621551 64082523)) (.spT (.lf 58341014 58341014) (.lf 62529686 63990657))) (.lf 83089088 83089088)) (.spT (.spC (.spT (.lf 58257928 58257928) (.lf 62461185 63922845)) (.spT (.lf 58177009 58177009) (.lf 62369956 63831616))) (.lf 82913272 82913272))) (.spC (.spT (.spC (.spT (.lf 58098208 58098208) (.lf 62308900 63710576)) (.spT (.lf 58021482 58021482) (.lf 62217893 63649905))) (.lf 82748380 82748380)) (.spT (.spC (.spT (.lf 57946787 57946787) (.lf 62157089 63584725)) (.spT (.lf 57874081 57874081) (.lf 62096507 63493853))) (.lf 82593955 82593955)))) (.spC (.spC (.spT (.spC (.spT (.lf 57803321 57803321) (.lf 62005573 63433894)) (.spT (.lf 57734469 57734469) (.lf 61945110 63343198))) (.lf 82449565 82449565)) (.spT (.spC (.spT (.lf 57667486 57667486) (.lf 61884587 63278469)) (.spT (.lf 57602333 57602333) (.lf 61824241 63218123))) (.lf 82314805 82314805))) (.spC (.spT (.spC (.spT (.lf 57538975 57538975) (.lf 61763925 63128155)) (.spT (.lf 57477375 57477375) (.lf 61703667 63067897))) (.lf 82189291 82189291)) (.spT (.spC (.spT (.lf 57417500 57417500) (.lf 61673538 63033440)) (.spT (.lf 57359314 57359314) (.lf 61613369 62973271))) (.lf 82072663 82072663))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57302787 57302787) (.lf 61554777 62885238)) (.spT (.lf 57247885 57247885) (.lf 61494724 62825185))) (.lf 81964578 81964578)) (.spT (.spC (.spT (.lf 57194579 57194579) (.lf 61464697 62790691)) (.spT (.lf 57142837 57142837) (.lf 61404702 62730697))) (.lf 81864715 81864715))) (.spC (.spT (.spC (.spT (.lf 57092631 57092631) (.lf 61344810 62671228)) (.spT (.lf 57043933 57043933) (.lf 61314856 62611321))) (.lf 81772767 81772767)) (.spT (.spC (.spT (.lf 56996713 56996713) (.lf 61284932 62581697)) (.spT (.lf 56950946 56950946) (.lf 61225083 62551772))) (.lf 81688446 81688446)))) (.spC (.spC (.spT (.spC (.spT (.lf 56906606 56906606) (.lf 61194983 62487366)) (.spT (.lf 56863665 56863665) (.lf 61165088 62427576))) (.lf 81611478 81611478)) (.spT (.spC (.spT (.lf 56822101 56822101) (.lf 61086331 62378984)) (.spT (.lf 56781887 56781887) (.lf 61086331 62349186))) (.lf 81541603 81541603))) (.spC (.spT (.spC (.spT (.lf 56743002 56743002) (.lf 61026764 62314894)) (.spT (.lf 56705421 56705421) (.lf 61026764 62285125))) (.lf 81478576 81478576)) (.spT (.spC (.spT (.lf 56669121 56669121) (.lf 60967197 62225827)) (.spT (.lf 56634083 56634083) (.lf 60937457 62196087))) (.lf 81422162 81422162)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p0 c4_B0b_sub_142_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p2 c4_B0b_sub_142_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p4 c4_B0b_sub_142_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p6 c4_B0b_sub_142_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p8 c4_B0b_sub_142_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p10 c4_B0b_sub_142_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p12 c4_B0b_sub_142_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) c4_B0b_sub_142_p14 c4_B0b_sub_142_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34305227 34305227) (.lf 36448633 37086235)) (.spT (.lf 34284599 34284599) (.lf 36430853 37068455))) (.lf 46686772 46686772)) (.spT (.spC (.spT (.lf 34264199 34264199) (.lf 36413073 37048329)) (.spT (.lf 34244024 34244024) (.lf 36395302 37030558))) (.lf 46650537 46650537))) (.spC (.spT (.spC (.spT (.lf 34224072 34224072) (.lf 36377539 37012911)) (.spT (.lf 34204341 34204341) (.lf 36359785 36995157))) (.lf 46615366 46615366)) (.spT (.spC (.spT (.lf 34184829 34184829) (.lf 36342032 36977499)) (.spT (.lf 34165535 34165535) (.lf 36324295 36959763))) (.lf 46581241 46581241)))) (.spC (.spC (.spT (.spC (.spT (.lf 34146457 34146457) (.lf 36306498 36942033)) (.spT (.lf 34127593 34127593) (.lf 36306498 36924306))) (.lf 46548144 46548144)) (.spT (.spC (.spT (.lf 34108941 34108941) (.lf 36271060 36888981)) (.spT (.lf 34090500 34090500) (.lf 36253349 36871270))) (.lf 46516060 46516060))) (.spC (.spT (.spC (.spT (.lf 34072267 34072267) (.lf 36235673 36853697)) (.spT (.lf 34054241 34054241) (.lf 36217980 36836004))) (.lf 46484971 46484971)) (.spT (.spC (.spT (.lf 34036420 34036420) (.lf 36200296 36815974)) (.spT (.lf 34018803 34018803) (.lf 36182611 36815974))) (.lf 46454862 46454862))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34001388 34001388) (.lf 36165004 36780739)) (.spT (.lf 33984174 33984174) (.lf 36165004 36763071))) (.lf 46425716 46425716)) (.spT (.spC (.spT (.lf 33967158 33967158) (.lf 36129686 36753574)) (.spT (.lf 33950339 33950339) (.lf 36129686 36735915))) (.lf 46397519 46397519))) (.spC (.spT (.spC (.spT (.lf 33933716 33933716) (.lf 36094438 36718413)) (.spT (.lf 33917286 33917286) (.lf 36094438 36700772))) (.lf 46370255 46370255)) (.spT (.spC (.spT (.lf 33901050 33901050) (.lf 36067196 36683161)) (.spT (.lf 33885004 33885004) (.lf 36067196 36665567))) (.lf 46343910 46343910)))) (.spC (.spC (.spT (.spC (.spT (.lf 33869147 33869147) (.lf 36049567 36645553)) (.spT (.lf 33853479 33853479) (.lf 36031982 36627968))) (.lf 46318470 46318470)) (.spT (.spC (.spT (.lf 33837997 33837997) (.lf 36031974 36628007)) (.spT (.lf 33822700 33822700) (.lf 36014397 36610430))) (.lf 46293920 46293920))) (.spC (.spT (.spC (.spT (.lf 33807587 33807587) (.lf 36001642 36592961)) (.spT (.lf 33792655 33792655) (.lf 35984063 36575382))) (.lf 46270248 46270248)) (.spT (.spC (.spT (.lf 33777905 33777905) (.lf 35961676 36557862)) (.spT (.lf 33763334 33763334) (.lf 35961676 36540311))) (.lf 46247440 46247440)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33748941 33748941) (.lf 35944568 36540605)) (.spT (.lf 33734725 33734725) (.lf 35927026 36523062))) (.lf 46225482 46225482)) (.spT (.spC (.spT (.lf 33720684 33720684) (.lf 35909492 36500744)) (.spT (.lf 33706817 33706817) (.lf 35909492 36483210))) (.lf 46204363 46204363))) (.spC (.spT (.spC (.spT (.lf 33693122 33693122) (.lf 35891958 36468159)) (.spT (.lf 33679599 33679599) (.lf 35874432 36468159))) (.lf 46184070 46184070)) (.spT (.spC (.spT (.lf 33666247 33666247) (.lf 35874441 36445863)) (.spT (.lf 33653063 33653063) (.lf 35856924 36428346))) (.lf 46164590 46164590)))) (.spC (.spC (.spT (.spC (.spT (.lf 33640046 33640046) (.lf 35839416 36428386)) (.spT (.lf 33627196 33627196) (.lf 35839416 36410878))) (.lf 46145912 46145912)) (.spT (.spC (.spT (.lf 33614512 33614512) (.lf 35821925 36393436)) (.spT (.lf 33601991 33601991) (.lf 35804425 36375937))) (.lf 46128025 46128025))) (.spC (.spT (.spC (.spT (.lf 33589633 33589633) (.lf 35799594 36375995)) (.spT (.lf 33577436 33577436) (.lf 35782123 36358523))) (.lf 46110916 46110916)) (.spT (.spC (.spT (.lf 33565400 33565400) (.lf 35782123 36341107)) (.spT (.lf 33553523 33553523) (.lf 35764659 36341107))) (.lf 46094576 46094576))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33541804 33541804) (.lf 35764719 36318886)) (.spT (.lf 33530242 33530242) (.lf 35747264 36318886))) (.lf 46078992 46078992)) (.spT (.spC (.spT (.lf 33518836 33518836) (.lf 35747256 36301481)) (.spT (.lf 33507585 33507585) (.lf 35729810 36284035))) (.lf 46064156 46064156))) (.spC (.spT (.spC (.spT (.lf 33496487 33496487) (.lf 35712363 36281600)) (.spT (.lf 33485542 33485542) (.lf 35712363 36264153))) (.lf 46050055 46050055)) (.spT (.spC (.spT (.lf 33474748 33474748) (.lf 35694934 36264212)) (.spT (.lf 33464104 33464104) (.lf 35694934 36246774))) (.lf 46036680 46036680)))) (.spC (.spC (.spT (.spC (.spT (.lf 33453610 33453610) (.lf 35677496 36229386)) (.spT (.lf 33443265 33443265) (.lf 35677496 36229386))) (.lf 46024022 46024022)) (.spT (.spC (.spT (.lf 33433066 33433066) (.lf 35660076 36212015)) (.spT (.lf 33423014 33423014) (.lf 35660076 36212015))) (.lf 46012070 46012070))) (.spC (.spT (.spC (.spT (.lf 33413108 33413108) (.lf 35637811 36192182)) (.spT (.lf 33403345 33403345) (.lf 35637811 36192182))) (.lf 46000815 46000815)) (.spT (.spC (.spT (.lf 33393726 33393726) (.lf 35637811 36189780)) (.spT (.lf 33384249 33384249) (.lf 35620418 36172387))) (.lf 45990248 45990248)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58426313 58426313) (.lf 62621551 64082523)) (.spT (.lf 58341014 58341014) (.lf 62529686 63990657))) (.lf 83089088 83089088)) (.spT (.spC (.spT (.lf 58257928 58257928) (.lf 62461185 63922845)) (.spT (.lf 58177009 58177009) (.lf 62369956 63831616))) (.lf 82913272 82913272))) (.spC (.spT (.spC (.spT (.lf 58098208 58098208) (.lf 62308900 63710576)) (.spT (.lf 58021482 58021482) (.lf 62217893 63649905))) (.lf 82748380 82748380)) (.spT (.spC (.spT (.lf 57946787 57946787) (.lf 62157089 63584725)) (.spT (.lf 57874081 57874081) (.lf 62096507 63493853))) (.lf 82593955 82593955)))) (.spC (.spC (.spT (.spC (.spT (.lf 57803321 57803321) (.lf 62005573 63433894)) (.spT (.lf 57734469 57734469) (.lf 61945110 63343198))) (.lf 82449565 82449565)) (.spT (.spC (.spT (.lf 57667486 57667486) (.lf 61884587 63278469)) (.spT (.lf 57602333 57602333) (.lf 61824241 63218123))) (.lf 82314805 82314805))) (.spC (.spT (.spC (.spT (.lf 57538975 57538975) (.lf 61763925 63128155)) (.spT (.lf 57477375 57477375) (.lf 61703667 63067897))) (.lf 82189291 82189291)) (.spT (.spC (.spT (.lf 57417500 57417500) (.lf 61673538 63033440)) (.spT (.lf 57359314 57359314) (.lf 61613369 62973271))) (.lf 82072663 82072663))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57302787 57302787) (.lf 61554777 62885238)) (.spT (.lf 57247885 57247885) (.lf 61494724 62825185))) (.lf 81964578 81964578)) (.spT (.spC (.spT (.lf 57194579 57194579) (.lf 61464697 62790691)) (.spT (.lf 57142837 57142837) (.lf 61404702 62730697))) (.lf 81864715 81864715))) (.spC (.spT (.spC (.spT (.lf 57092631 57092631) (.lf 61344810 62671228)) (.spT (.lf 57043933 57043933) (.lf 61314856 62611321))) (.lf 81772767 81772767)) (.spT (.spC (.spT (.lf 56996713 56996713) (.lf 61284932 62581697)) (.spT (.lf 56950946 56950946) (.lf 61225083 62551772))) (.lf 81688446 81688446)))) (.spC (.spC (.spT (.spC (.spT (.lf 56906606 56906606) (.lf 61194983 62487366)) (.spT (.lf 56863665 56863665) (.lf 61165088 62427576))) (.lf 81611478 81611478)) (.spT (.spC (.spT (.lf 56822101 56822101) (.lf 61086331 62378984)) (.spT (.lf 56781887 56781887) (.lf 61086331 62349186))) (.lf 81541603 81541603))) (.spC (.spT (.spC (.spT (.lf 56743002 56743002) (.lf 61026764 62314894)) (.spT (.lf 56705421 56705421) (.lf 61026764 62285125))) (.lf 81478576 81478576)) (.spT (.spC (.spT (.lf 56669121 56669121) (.lf 60967197 62225827)) (.spT (.lf 56634083 56634083) (.lf 60937457 62196087))) (.lf 81422162 81422162)))))) = true) :=
  ⟨c4_B0b_sub_140, c4_B0b_sub_141, c4_B0b_sub_142⟩
