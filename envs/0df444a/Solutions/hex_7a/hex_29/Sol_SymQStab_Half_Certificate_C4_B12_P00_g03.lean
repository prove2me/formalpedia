-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:57.769523+00:00
-- url     : https://prove2.me/submissions/378fbe53-10e2-40ac-82d3-b5c010b5f529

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_25_p0 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7918230 16335786) (.lf 9652700 19917842)) (.spT (.lf 7906677 16289369) (.lf 9638615 19866199))) (.lf 13092958 27021715)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p1 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7887405 16242660) (.lf 9615122 19810772)) (.spT (.lf 7879718 16199280) (.lf 9605751 19763914))) (.lf 13067410 26919526)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p2 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7860506 16160752) (.lf 9582331 19716695)) (.spT (.lf 7848997 16119192) (.lf 9568302 19669929))) (.lf 13041913 26830285)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p3 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7796379 16037059) (.lf 9549632 19618171)) (.spT (.lf 7781137 15992718) (.lf 9530962 19566829))) (.lf 13016465 26741218)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p4 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7769757 15953955) (.lf 9517023 19522839)) (.spT (.lf 7758348 15921929) (.lf 9503048 19485572))) (.lf 12991067 26645962)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p5 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7743209 15869770) (.lf 9484505 19426460)) (.spT (.lf 7728027 15793275) (.lf 9465908 19379967))) (.lf 12965718 26563579)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p6 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7712948 15762841) (.lf 9447438 19342534)) (.spT (.lf 7697794 15714191) (.lf 9428877 19286852))) (.lf 12940419 26475008)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p7 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7653540 15680354) (.lf 9419742 19249553)) (.spT (.lf 7646015 15610055) (.lf 9410480 19212504))) (.lf 12915170 26386635)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p8 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7631094 15561410) (.lf 9392115 19156829)) (.spT (.lf 7616072 15531511) (.lf 9373627 19119852))) (.lf 12889966 26298471)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p9 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7601929 15487132) (.lf 9356220 19068810)) (.spT (.lf 7594512 15454114) (.lf 9347092 19032298))) (.lf 12864815 26223018)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p10 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7579694 15414600) (.lf 9328854 18985802)) (.spT (.lf 7572292 15381646) (.lf 9319744 18949361))) (.lf 12839713 26135160)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p11 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7557509 15347669) (.lf 9301550 18908418)) (.spT (.lf 7546417 15307388) (.lf 9287898 18862912))) (.lf 12827186 26060001)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p12 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7535433 15269969) (.lf 9274379 18820317)) (.spT (.lf 7484515 15204432) (.lf 9256211 18783982))) (.lf 12802243 25985244)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p13 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7441119 15129031) (.lf 9247216 18741225)) (.spT (.lf 7426529 15090785) (.lf 9229085 18695896))) (.lf 12777263 25910304)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p14 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7418771 15062821) (.lf 9219443 18664166)) (.spT (.lf 7404352 15025023) (.lf 9201524 18619368))) (.lf 12764724 25835364)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_25_p15 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7397114 14994781) (.lf 9192530 18585613)) (.spT (.lf 7382722 14957057) (.lf 9174645 18540903))) (.lf 12739842 25760716)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_25 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7918230 16335786) (.lf 9652700 19917842)) (.spT (.lf 7906677 16289369) (.lf 9638615 19866199))) (.lf 13092958 27021715)) (.spT (.spC (.spT (.lf 7887405 16242660) (.lf 9615122 19810772)) (.spT (.lf 7879718 16199280) (.lf 9605751 19763914))) (.lf 13067410 26919526))) (.spC (.spT (.spC (.spT (.lf 7860506 16160752) (.lf 9582331 19716695)) (.spT (.lf 7848997 16119192) (.lf 9568302 19669929))) (.lf 13041913 26830285)) (.spT (.spC (.spT (.lf 7796379 16037059) (.lf 9549632 19618171)) (.spT (.lf 7781137 15992718) (.lf 9530962 19566829))) (.lf 13016465 26741218)))) (.spC (.spC (.spT (.spC (.spT (.lf 7769757 15953955) (.lf 9517023 19522839)) (.spT (.lf 7758348 15921929) (.lf 9503048 19485572))) (.lf 12991067 26645962)) (.spT (.spC (.spT (.lf 7743209 15869770) (.lf 9484505 19426460)) (.spT (.lf 7728027 15793275) (.lf 9465908 19379967))) (.lf 12965718 26563579))) (.spC (.spT (.spC (.spT (.lf 7712948 15762841) (.lf 9447438 19342534)) (.spT (.lf 7697794 15714191) (.lf 9428877 19286852))) (.lf 12940419 26475008)) (.spT (.spC (.spT (.lf 7653540 15680354) (.lf 9419742 19249553)) (.spT (.lf 7646015 15610055) (.lf 9410480 19212504))) (.lf 12915170 26386635))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7631094 15561410) (.lf 9392115 19156829)) (.spT (.lf 7616072 15531511) (.lf 9373627 19119852))) (.lf 12889966 26298471)) (.spT (.spC (.spT (.lf 7601929 15487132) (.lf 9356220 19068810)) (.spT (.lf 7594512 15454114) (.lf 9347092 19032298))) (.lf 12864815 26223018))) (.spC (.spT (.spC (.spT (.lf 7579694 15414600) (.lf 9328854 18985802)) (.spT (.lf 7572292 15381646) (.lf 9319744 18949361))) (.lf 12839713 26135160)) (.spT (.spC (.spT (.lf 7557509 15347669) (.lf 9301550 18908418)) (.spT (.lf 7546417 15307388) (.lf 9287898 18862912))) (.lf 12827186 26060001)))) (.spC (.spC (.spT (.spC (.spT (.lf 7535433 15269969) (.lf 9274379 18820317)) (.spT (.lf 7484515 15204432) (.lf 9256211 18783982))) (.lf 12802243 25985244)) (.spT (.spC (.spT (.lf 7441119 15129031) (.lf 9247216 18741225)) (.spT (.lf 7426529 15090785) (.lf 9229085 18695896))) (.lf 12777263 25910304))) (.spC (.spT (.spC (.spT (.lf 7418771 15062821) (.lf 9219443 18664166)) (.spT (.lf 7404352 15025023) (.lf 9201524 18619368))) (.lf 12764724 25835364)) (.spT (.spC (.spT (.lf 7397114 14994781) (.lf 9192530 18585613)) (.spT (.lf 7382722 14957057) (.lf 9174645 18540903))) (.lf 12739842 25760716)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p0 c4_B12_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p2 c4_B12_sub_25_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p4 c4_B12_sub_25_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p6 c4_B12_sub_25_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p8 c4_B12_sub_25_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p10 c4_B12_sub_25_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p12 c4_B12_sub_25_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B12_sub_25_p14 c4_B12_sub_25_p15))))

private theorem c4_B12_sub_26_p0 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 27802175 61999981) (.lf 27802175 61999981)) (.spC (.lf 27425014 60194995) (.lf 27425014 60194995))) (.spC (.spC (.lf 27160294 58736693) (.lf 27160294 58736693)) (.spC (.lf 27001462 57624868) (.lf 27001462 57624868)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_26_p1 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 26924912 56693056) (.lf 26924912 56693056)) (.spC (.lf 26872375 55931278) (.lf 26872375 55931278))) (.spC (.spC (.lf 26898644 55300841) (.lf 26898644 55300841)) (.spC (.lf 26924912 54775477) (.lf 26924912 54775477)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_26 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 27802175 61999981) (.lf 27802175 61999981)) (.spC (.lf 27425014 60194995) (.lf 27425014 60194995))) (.spC (.spC (.lf 27160294 58736693) (.lf 27160294 58736693)) (.spC (.lf 27001462 57624868) (.lf 27001462 57624868)))) (.spC (.spC (.spC (.lf 26924912 56693056) (.lf 26924912 56693056)) (.spC (.lf 26872375 55931278) (.lf 26872375 55931278))) (.spC (.spC (.lf 26898644 55300841) (.lf 26898644 55300841)) (.spC (.lf 26924912 54775477) (.lf 26924912 54775477))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B12_sub_26_p0 c4_B12_sub_26_p1)

private theorem c4_B12_sub_27_p0 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 46322149 103609561) (.lf 46322149 103609561)) (.spC (.lf 46367386 102071521) (.lf 46367386 102071521))) (.spC (.spC (.lf 46503095 100848277) (.lf 46503095 100848277)) (.spC (.lf 46685103 99983738) (.lf 46685103 99983738)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_27_p1 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 46957785 99245453) (.lf 46957785 99245453)) (.spC (.lf 47326081 98739046) (.lf 47326081 98739046))) (.spC (.spC (.lf 47649697 98322135) (.lf 47649697 98322135)) (.spC (.lf 48023420 98041843) (.lf 48023420 98041843)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_27 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 46322149 103609561) (.lf 46322149 103609561)) (.spC (.lf 46367386 102071521) (.lf 46367386 102071521))) (.spC (.spC (.lf 46503095 100848277) (.lf 46503095 100848277)) (.spC (.lf 46685103 99983738) (.lf 46685103 99983738)))) (.spC (.spC (.spC (.lf 46957785 99245453) (.lf 46957785 99245453)) (.spC (.lf 47326081 98739046) (.lf 47326081 98739046))) (.spC (.spC (.lf 47649697 98322135) (.lf 47649697 98322135)) (.spC (.lf 48023420 98041843) (.lf 48023420 98041843))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B12_sub_27_p0 c4_B12_sub_27_p1)

private theorem c4_B12_sub_28_p0 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 83128531 187337522) (.lf 83128531 187337522)) (.spC (.lf 84026777 186194300) (.lf 84026777 186194300))) (.spC (.spC (.lf 84935673 185446462) (.lf 84935673 185446462)) (.spC (.lf 86020314 185029292) (.lf 86020314 185029292)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_28_p1 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 87457256 184762062) (.lf 87457256 184762062)) (.spC (.lf 89531341 184848482) (.lf 89531341 184848482))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_28 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 83128531 187337522) (.lf 83128531 187337522)) (.spC (.lf 84026777 186194300) (.lf 84026777 186194300))) (.spC (.spC (.lf 84935673 185446462) (.lf 84935673 185446462)) (.spC (.lf 86020314 185029292) (.lf 86020314 185029292)))) (.spC (.spC (.lf 87457256 184762062) (.lf 87457256 184762062)) (.spC (.lf 89531341 184848482) (.lf 89531341 184848482)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B12_sub_28_p0 c4_B12_sub_28_p1)

theorem c4_B12_sub_29 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 157517836 356055183) (.lf 157517836 356055183)) (.spC (.lf 162523368 356368029) (.lf 162523368 356368029))) (.spC (.spC (.lf 167523549 357638296) (.lf 167523549 357638296)) (.spC (.lf 172167767 359628675) (.lf 172167767 359628675)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_30 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 254305812 584312944) (.lf 302801339 700229082)) (.spT (.lf 264631364 587452232) (.lf 313637172 703841026))) (.spC (.spT (.lf 272191150 590603625) (.lf 324097369 708342123)) (.spT (.lf 281727302 595936916) (.lf 333899025 713323292)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_31 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 500107454 1170301255) (.lf 592719946 1406463108)) (.spT (.lf 534780896 1185804239) (.lf 633814396 1425960475))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_32 :
    evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 981164653 2359739252) (.lf 981164653 2359739252)) (.lf 1152193354 2827817802)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_34_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13742661 27692820) (.lf 17245692 34833614)) (.spT (.lf 13675689 27341414) (.lf 17161649 34581484))) (.spC (.spT (.lf 13609288 27109910) (.lf 17078323 34314828)) (.spT (.lf 13410256 26895548) (.lf 16995176 34065388)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_34_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13344669 26549389) (.lf 16912056 33816288)) (.spT (.lf 13148218 26337756) (.lf 16829719 33569276))) (.spC (.spT (.lf 13096958 26136431) (.lf 16764106 33339757)) (.spT (.lf 13033132 25828793) (.lf 16682409 33127347)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_34_p2 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12970752 25639986) (.lf 16602562 32903607)) (.spT (.lf 12920183 25457940) (.lf 16537835 32693243))) (.spC (.spT (.lf 12741114 25147842) (.lf 16473359 32483635)) (.spT (.lf 12691441 24983771) (.lf 16409136 32290964)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_34_p3 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12514262 24692819) (.lf 16345158 32099219)) (.spT (.lf 12465473 24530523) (.lf 16281434 31908048))) (.spC (.spT (.lf 12429048 24361746) (.lf 16233858 31717713)) (.spT (.lf 12380591 24200554) (.lf 16170568 31527843)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_34 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 13742661 27692820) (.lf 17245692 34833614)) (.spT (.lf 13675689 27341414) (.lf 17161649 34581484))) (.spC (.spT (.lf 13609288 27109910) (.lf 17078323 34314828)) (.spT (.lf 13410256 26895548) (.lf 16995176 34065388)))) (.spC (.spC (.spT (.lf 13344669 26549389) (.lf 16912056 33816288)) (.spT (.lf 13148218 26337756) (.lf 16829719 33569276))) (.spC (.spT (.lf 13096958 26136431) (.lf 16764106 33339757)) (.spT (.lf 13033132 25828793) (.lf 16682409 33127347))))) (.spC (.spC (.spC (.spT (.lf 12970752 25639986) (.lf 16602562 32903607)) (.spT (.lf 12920183 25457940) (.lf 16537835 32693243))) (.spC (.spT (.lf 12741114 25147842) (.lf 16473359 32483635)) (.spT (.lf 12691441 24983771) (.lf 16409136 32290964)))) (.spC (.spC (.spT (.lf 12514262 24692819) (.lf 16345158 32099219)) (.spT (.lf 12465473 24530523) (.lf 16281434 31908048))) (.spC (.spT (.lf 12429048 24361746) (.lf 16233858 31717713)) (.spT (.lf 12380591 24200554) (.lf 16170568 31527843)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B12_sub_34_p0 c4_B12_sub_34_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B12_sub_34_p2 c4_B12_sub_34_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7918230 16335786) (.lf 9652700 19917842)) (.spT (.lf 7906677 16289369) (.lf 9638615 19866199))) (.lf 13092958 27021715)) (.spT (.spC (.spT (.lf 7887405 16242660) (.lf 9615122 19810772)) (.spT (.lf 7879718 16199280) (.lf 9605751 19763914))) (.lf 13067410 26919526))) (.spC (.spT (.spC (.spT (.lf 7860506 16160752) (.lf 9582331 19716695)) (.spT (.lf 7848997 16119192) (.lf 9568302 19669929))) (.lf 13041913 26830285)) (.spT (.spC (.spT (.lf 7796379 16037059) (.lf 9549632 19618171)) (.spT (.lf 7781137 15992718) (.lf 9530962 19566829))) (.lf 13016465 26741218)))) (.spC (.spC (.spT (.spC (.spT (.lf 7769757 15953955) (.lf 9517023 19522839)) (.spT (.lf 7758348 15921929) (.lf 9503048 19485572))) (.lf 12991067 26645962)) (.spT (.spC (.spT (.lf 7743209 15869770) (.lf 9484505 19426460)) (.spT (.lf 7728027 15793275) (.lf 9465908 19379967))) (.lf 12965718 26563579))) (.spC (.spT (.spC (.spT (.lf 7712948 15762841) (.lf 9447438 19342534)) (.spT (.lf 7697794 15714191) (.lf 9428877 19286852))) (.lf 12940419 26475008)) (.spT (.spC (.spT (.lf 7653540 15680354) (.lf 9419742 19249553)) (.spT (.lf 7646015 15610055) (.lf 9410480 19212504))) (.lf 12915170 26386635))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7631094 15561410) (.lf 9392115 19156829)) (.spT (.lf 7616072 15531511) (.lf 9373627 19119852))) (.lf 12889966 26298471)) (.spT (.spC (.spT (.lf 7601929 15487132) (.lf 9356220 19068810)) (.spT (.lf 7594512 15454114) (.lf 9347092 19032298))) (.lf 12864815 26223018))) (.spC (.spT (.spC (.spT (.lf 7579694 15414600) (.lf 9328854 18985802)) (.spT (.lf 7572292 15381646) (.lf 9319744 18949361))) (.lf 12839713 26135160)) (.spT (.spC (.spT (.lf 7557509 15347669) (.lf 9301550 18908418)) (.spT (.lf 7546417 15307388) (.lf 9287898 18862912))) (.lf 12827186 26060001)))) (.spC (.spC (.spT (.spC (.spT (.lf 7535433 15269969) (.lf 9274379 18820317)) (.spT (.lf 7484515 15204432) (.lf 9256211 18783982))) (.lf 12802243 25985244)) (.spT (.spC (.spT (.lf 7441119 15129031) (.lf 9247216 18741225)) (.spT (.lf 7426529 15090785) (.lf 9229085 18695896))) (.lf 12777263 25910304))) (.spC (.spT (.spC (.spT (.lf 7418771 15062821) (.lf 9219443 18664166)) (.spT (.lf 7404352 15025023) (.lf 9201524 18619368))) (.lf 12764724 25835364)) (.spT (.spC (.spT (.lf 7397114 14994781) (.lf 9192530 18585613)) (.spT (.lf 7382722 14957057) (.lf 9174645 18540903))) (.lf 12739842 25760716)))))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 27802175 61999981) (.lf 27802175 61999981)) (.spC (.lf 27425014 60194995) (.lf 27425014 60194995))) (.spC (.spC (.lf 27160294 58736693) (.lf 27160294 58736693)) (.spC (.lf 27001462 57624868) (.lf 27001462 57624868)))) (.spC (.spC (.spC (.lf 26924912 56693056) (.lf 26924912 56693056)) (.spC (.lf 26872375 55931278) (.lf 26872375 55931278))) (.spC (.spC (.lf 26898644 55300841) (.lf 26898644 55300841)) (.spC (.lf 26924912 54775477) (.lf 26924912 54775477))))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 46322149 103609561) (.lf 46322149 103609561)) (.spC (.lf 46367386 102071521) (.lf 46367386 102071521))) (.spC (.spC (.lf 46503095 100848277) (.lf 46503095 100848277)) (.spC (.lf 46685103 99983738) (.lf 46685103 99983738)))) (.spC (.spC (.spC (.lf 46957785 99245453) (.lf 46957785 99245453)) (.spC (.lf 47326081 98739046) (.lf 47326081 98739046))) (.spC (.spC (.lf 47649697 98322135) (.lf 47649697 98322135)) (.spC (.lf 48023420 98041843) (.lf 48023420 98041843))))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 83128531 187337522) (.lf 83128531 187337522)) (.spC (.lf 84026777 186194300) (.lf 84026777 186194300))) (.spC (.spC (.lf 84935673 185446462) (.lf 84935673 185446462)) (.spC (.lf 86020314 185029292) (.lf 86020314 185029292)))) (.spC (.spC (.lf 87457256 184762062) (.lf 87457256 184762062)) (.spC (.lf 89531341 184848482) (.lf 89531341 184848482)))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 157517836 356055183) (.lf 157517836 356055183)) (.spC (.lf 162523368 356368029) (.lf 162523368 356368029))) (.spC (.spC (.lf 167523549 357638296) (.lf 167523549 357638296)) (.spC (.lf 172167767 359628675) (.lf 172167767 359628675)))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 254305812 584312944) (.lf 302801339 700229082)) (.spT (.lf 264631364 587452232) (.lf 313637172 703841026))) (.spC (.spT (.lf 272191150 590603625) (.lf 324097369 708342123)) (.spT (.lf 281727302 595936916) (.lf 333899025 713323292)))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 500107454 1170301255) (.lf 592719946 1406463108)) (.spT (.lf 534780896 1185804239) (.lf 633814396 1425960475))) = true) ∧
    (evalC4Tree fn4_B12_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 981164653 2359739252) (.lf 981164653 2359739252)) (.lf 1152193354 2827817802)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 13742661 27692820) (.lf 17245692 34833614)) (.spT (.lf 13675689 27341414) (.lf 17161649 34581484))) (.spC (.spT (.lf 13609288 27109910) (.lf 17078323 34314828)) (.spT (.lf 13410256 26895548) (.lf 16995176 34065388)))) (.spC (.spC (.spT (.lf 13344669 26549389) (.lf 16912056 33816288)) (.spT (.lf 13148218 26337756) (.lf 16829719 33569276))) (.spC (.spT (.lf 13096958 26136431) (.lf 16764106 33339757)) (.spT (.lf 13033132 25828793) (.lf 16682409 33127347))))) (.spC (.spC (.spC (.spT (.lf 12970752 25639986) (.lf 16602562 32903607)) (.spT (.lf 12920183 25457940) (.lf 16537835 32693243))) (.spC (.spT (.lf 12741114 25147842) (.lf 16473359 32483635)) (.spT (.lf 12691441 24983771) (.lf 16409136 32290964)))) (.spC (.spC (.spT (.lf 12514262 24692819) (.lf 16345158 32099219)) (.spT (.lf 12465473 24530523) (.lf 16281434 31908048))) (.spC (.spT (.lf 12429048 24361746) (.lf 16233858 31717713)) (.spT (.lf 12380591 24200554) (.lf 16170568 31527843)))))) = true) :=
  ⟨c4_B12_sub_25, c4_B12_sub_26, c4_B12_sub_27, c4_B12_sub_28, c4_B12_sub_29, c4_B12_sub_30, c4_B12_sub_31, c4_B12_sub_32, c4_B12_bot_s0_4, c4_B12_sub_34⟩
