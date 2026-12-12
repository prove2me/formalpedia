-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:31.71024+00:00
-- url     : https://prove2.me/submissions/6a2354ce-e8c2-4ff5-94da-36ae2c479f1a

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_26_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8310665 15977245) (.lf 10131097 19459809)) (.spT (.lf 8298533 15937959) (.lf 10116307 19415440))) (.lf 13748544 26402052)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8282309 15892767) (.lf 10096529 19363449)) (.spT (.lf 8266180 15850371) (.lf 10076867 19314294))) (.lf 13708304 26314866)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p2 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8250043 15811392) (.lf 10057195 19268553)) (.spT (.lf 8233945 15773984) (.lf 10037571 19224399))) (.lf 13681543 26221117)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p3 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8221896 15733525) (.lf 10022882 19178891)) (.spT (.lf 8209846 15616318) (.lf 10008193 19134824))) (.lf 13654847 26127683)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p4 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8115945 15577868) (.lf 9988855 19089575)) (.spT (.lf 8100062 15535871) (.lf 9969307 19040705))) (.lf 13628463 26048334)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p5 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8084257 15496116) (.lf 9949855 18994112)) (.spT (.lf 8068406 15454201) (.lf 9930345 18945338))) (.lf 13601871 25968558)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p6 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8052632 15410905) (.lf 9910931 18895216)) (.spT (.lf 8044721 15385120) (.lf 9901195 18866009))) (.lf 13575279 25875498)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p7 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8029024 15345558) (.lf 9881876 18819655)) (.spT (.lf 8021129 15310107) (.lf 9872159 18780788))) (.lf 13548790 25796033)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p8 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8005584 15194382) (.lf 9853026 18735313)) (.spT (.lf 7989825 15152863) (.lf 9833630 18686824))) (.lf 13522531 25717566)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p9 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7974235 15113679) (.lf 9814443 18640744)) (.spT (.lf 7958507 15081920) (.lf 9795085 18602028))) (.lf 13496146 25638410)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p10 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7958675 15055213) (.lf 9795293 18575396)) (.spT (.lf 7942978 15013856) (.lf 9775973 18527096))) (.lf 13469812 25559408)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p11 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7928396 14984616) (.lf 9758026 18491406)) (.spT (.lf 7912896 14943778) (.lf 9738948 18443713))) (.lf 13443529 25480560)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p12 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7904396 14907525) (.lf 9728488 18403700)) (.spT (.lf 7851149 14838665) (.lf 9709634 18365993))) (.lf 13430362 25414802)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p13 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7843438 14805492) (.lf 9700097 18329355)) (.spT (.lf 7790405 14736877) (.lf 9681280 18291722))) (.lf 13404157 25336185)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p14 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7782760 14698089) (.lf 9671780 18249445)) (.spT (.lf 7767648 14667424) (.lf 9652999 18211885))) (.lf 13378002 25270773)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_26_p15 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7756281 14638063) (.lf 9638873 18177337)) (.spT (.lf 7741191 14607443) (.lf 9620120 18139831))) (.lf 13358425 25198989)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_26 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8310665 15977245) (.lf 10131097 19459809)) (.spT (.lf 8298533 15937959) (.lf 10116307 19415440))) (.lf 13748544 26402052)) (.spT (.spC (.spT (.lf 8282309 15892767) (.lf 10096529 19363449)) (.spT (.lf 8266180 15850371) (.lf 10076867 19314294))) (.lf 13708304 26314866))) (.spC (.spT (.spC (.spT (.lf 8250043 15811392) (.lf 10057195 19268553)) (.spT (.lf 8233945 15773984) (.lf 10037571 19224399))) (.lf 13681543 26221117)) (.spT (.spC (.spT (.lf 8221896 15733525) (.lf 10022882 19178891)) (.spT (.lf 8209846 15616318) (.lf 10008193 19134824))) (.lf 13654847 26127683)))) (.spC (.spC (.spT (.spC (.spT (.lf 8115945 15577868) (.lf 9988855 19089575)) (.spT (.lf 8100062 15535871) (.lf 9969307 19040705))) (.lf 13628463 26048334)) (.spT (.spC (.spT (.lf 8084257 15496116) (.lf 9949855 18994112)) (.spT (.lf 8068406 15454201) (.lf 9930345 18945338))) (.lf 13601871 25968558))) (.spC (.spT (.spC (.spT (.lf 8052632 15410905) (.lf 9910931 18895216)) (.spT (.lf 8044721 15385120) (.lf 9901195 18866009))) (.lf 13575279 25875498)) (.spT (.spC (.spT (.lf 8029024 15345558) (.lf 9881876 18819655)) (.spT (.lf 8021129 15310107) (.lf 9872159 18780788))) (.lf 13548790 25796033))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8005584 15194382) (.lf 9853026 18735313)) (.spT (.lf 7989825 15152863) (.lf 9833630 18686824))) (.lf 13522531 25717566)) (.spT (.spC (.spT (.lf 7974235 15113679) (.lf 9814443 18640744)) (.spT (.lf 7958507 15081920) (.lf 9795085 18602028))) (.lf 13496146 25638410))) (.spC (.spT (.spC (.spT (.lf 7958675 15055213) (.lf 9795293 18575396)) (.spT (.lf 7942978 15013856) (.lf 9775973 18527096))) (.lf 13469812 25559408)) (.spT (.spC (.spT (.lf 7928396 14984616) (.lf 9758026 18491406)) (.spT (.lf 7912896 14943778) (.lf 9738948 18443713))) (.lf 13443529 25480560)))) (.spC (.spC (.spT (.spC (.spT (.lf 7904396 14907525) (.lf 9728488 18403700)) (.spT (.lf 7851149 14838665) (.lf 9709634 18365993))) (.lf 13430362 25414802)) (.spT (.spC (.spT (.lf 7843438 14805492) (.lf 9700097 18329355)) (.spT (.lf 7790405 14736877) (.lf 9681280 18291722))) (.lf 13404157 25336185))) (.spC (.spT (.spC (.spT (.lf 7782760 14698089) (.lf 9671780 18249445)) (.spT (.lf 7767648 14667424) (.lf 9652999 18211885))) (.lf 13378002 25270773)) (.spT (.spC (.spT (.lf 7756281 14638063) (.lf 9638873 18177337)) (.spT (.lf 7741191 14607443) (.lf 9620120 18139831))) (.lf 13358425 25198989)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p0 c4_B10_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p2 c4_B10_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p4 c4_B10_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p6 c4_B10_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p8 c4_B10_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p10 c4_B10_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p12 c4_B10_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B10_sub_26_p14 c4_B10_sub_26_p15))))

private theorem c4_B10_sub_27_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 29278923 60389636) (.lf 29278923 60389636)) (.spC (.lf 28881728 58659002) (.lf 28881728 58659002))) (.spC (.spC (.lf 28546753 57317348) (.lf 28546753 57317348)) (.spC (.lf 28379813 56232237) (.lf 28379813 56232237)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_27_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 28272602 55363031) (.lf 28272602 55363031)) (.spC (.lf 28217382 54672782) (.lf 28217382 54672782))) (.spC (.spC (.lf 28217490 54067193) (.lf 28217490 54067193)) (.spC (.lf 28217490 53571182) (.lf 28217490 53571182)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_27 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 29278923 60389636) (.lf 29278923 60389636)) (.spC (.lf 28881728 58659002) (.lf 28881728 58659002))) (.spC (.spC (.lf 28546753 57317348) (.lf 28546753 57317348)) (.spC (.lf 28379813 56232237) (.lf 28379813 56232237)))) (.spC (.spC (.spC (.lf 28272602 55363031) (.lf 28272602 55363031)) (.spC (.lf 28217382 54672782) (.lf 28217382 54672782))) (.spC (.spC (.lf 28217490 54067193) (.lf 28217490 54067193)) (.spC (.lf 28217490 53571182) (.lf 28217490 53571182))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B10_sub_27_p0 c4_B10_sub_27_p1)

private theorem c4_B10_sub_28_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 48749395 100925275) (.lf 48749395 100925275)) (.spC (.lf 48797002 99497070) (.lf 48797002 99497070))) (.spC (.spC (.lf 48939822 98400622) (.lf 48939822 98400622)) (.spC (.lf 49083481 97538669) (.lf 49083481 97538669)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_28_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 49417765 96958162) (.lf 49417765 96958162)) (.spC (.lf 49659535 96474622) (.lf 49659535 96474622))) (.spC (.spC (.lf 49999342 96134149) (.lf 49999342 96134149)) (.spC (.lf 50342475 95889054) (.lf 50342475 95889054)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_28 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 48749395 100925275) (.lf 48749395 100925275)) (.spC (.lf 48797002 99497070) (.lf 48797002 99497070))) (.spC (.spC (.lf 48939822 98400622) (.lf 48939822 98400622)) (.spC (.lf 49083481 97538669) (.lf 49083481 97538669)))) (.spC (.spC (.spC (.lf 49417765 96958162) (.lf 49417765 96958162)) (.spC (.lf 49659535 96474622) (.lf 49659535 96474622))) (.spC (.spC (.lf 49999342 96134149) (.lf 49999342 96134149)) (.spC (.lf 50342475 95889054) (.lf 50342475 95889054))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B10_sub_28_p0 c4_B10_sub_28_p1)

private theorem c4_B10_sub_29_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 87589855 182468714) (.lf 87589855 182468714)) (.spC (.lf 88535379 181609148) (.lf 88535379 181609148))) (.spC (.spC (.lf 89362244 180954875) (.lf 89362244 180954875)) (.spC (.lf 90372235 180647486) (.lf 90372235 180647486)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_29_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 91344587 180457769) (.lf 91344587 180457769)) (.spC (.lf 92331611 180457769) (.lf 92331611 180457769))) (.spC (.spC (.lf 93326422 180637051) (.lf 93326422 180637051)) (.spC (.lf 94426537 180820404) (.lf 94426537 180820404)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_29 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 87589855 182468714) (.lf 87589855 182468714)) (.spC (.lf 88535379 181609148) (.lf 88535379 181609148))) (.spC (.spC (.lf 89362244 180954875) (.lf 89362244 180954875)) (.spC (.lf 90372235 180647486) (.lf 90372235 180647486)))) (.spC (.spC (.spC (.lf 91344587 180457769) (.lf 91344587 180457769)) (.spC (.lf 92331611 180457769) (.lf 92331611 180457769))) (.spC (.spC (.lf 93326422 180637051) (.lf 93326422 180637051)) (.spC (.lf 94426537 180820404) (.lf 94426537 180820404))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B10_sub_29_p0 c4_B10_sub_29_p1)

private theorem c4_B10_sub_30_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.lf 165900162 347063457) (.lf 165900162 347063457)) (.spC (.lf 170827890 347884745) (.lf 170827890 347884745))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_30_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.lf 174545957 349053088) (.lf 175747355 349567973)) (.spC (.spT (.lf 151355971 293667690) (.lf 179384855 351126901)) (.spT (.lf 153141882 294757013) (.lf 181501490 352185219)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_30 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 165900162 347063457) (.lf 165900162 347063457)) (.spC (.lf 170827890 347884745) (.lf 170827890 347884745))) (.spC (.spC (.lf 174545957 349053088) (.lf 175747355 349567973)) (.spC (.spT (.lf 151355971 293667690) (.lf 179384855 351126901)) (.spT (.lf 153141882 294757013) (.lf 181501490 352185219))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B10_sub_30_p0 c4_B10_sub_30_p1)

theorem c4_B10_sub_31 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 268773625 570521104) (.lf 318546519 682510115)) (.spT (.lf 276836983 573949794) (.lf 329629151 687259815))) (.spC (.spT (.lf 286984631 578227037) (.lf 340129933 692489437)) (.spT (.lf 293866132 581703340) (.lf 349905719 697882974)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_32 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 525897480 1143563506) (.lf 623285902 1374861009)) (.spT (.lf 560391260 1163377775) (.lf 664167419 1396874134))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_33 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1027917647 2315897108) (.lf 1027917647 2315897108)) (.lf 1207095953 2777988527)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_35_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14419083 27023749) (.lf 18094536 34091927)) (.spT (.lf 14334843 26800761) (.lf 17988823 33827645))) (.spC (.spT (.lf 14265093 26589759) (.lf 17901293 33582452)) (.spT (.lf 14056470 26240601) (.lf 17814140 33338423)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_35_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13987922 26032212) (.lf 17727267 33095420)) (.spT (.lf 13850845 25773109) (.lf 17640877 32870806))) (.spC (.spT (.lf 13714967 25515851) (.lf 17555158 32647634)) (.spT (.lf 13661497 25321222) (.lf 17486716 32425200)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_35_p2 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13582806 25143974) (.lf 17385991 32207033)) (.spT (.lf 13462202 24900516) (.lf 17318209 32003688))) (.spC (.spT (.lf 13342332 24675149) (.lf 17250692 31818014)) (.spT (.lf 13290315 24501234) (.lf 17183437 31616251)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_35_p3 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13104775 24227630) (.lf 17116441 31448628)) (.spT (.lf 13053684 24055589) (.lf 17049710 31248436))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_35_p4 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13002792 23917454) (.lf 16983239 31082258)) (.spT (.spC (.lf 12952099 23746753) (.lf 12952099 23746753)) (.lf 16917027 30883624))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_35 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 14419083 27023749) (.lf 18094536 34091927)) (.spT (.lf 14334843 26800761) (.lf 17988823 33827645))) (.spC (.spT (.lf 14265093 26589759) (.lf 17901293 33582452)) (.spT (.lf 14056470 26240601) (.lf 17814140 33338423)))) (.spC (.spC (.spT (.lf 13987922 26032212) (.lf 17727267 33095420)) (.spT (.lf 13850845 25773109) (.lf 17640877 32870806))) (.spC (.spT (.lf 13714967 25515851) (.lf 17555158 32647634)) (.spT (.lf 13661497 25321222) (.lf 17486716 32425200))))) (.spC (.spC (.spC (.spT (.lf 13582806 25143974) (.lf 17385991 32207033)) (.spT (.lf 13462202 24900516) (.lf 17318209 32003688))) (.spC (.spT (.lf 13342332 24675149) (.lf 17250692 31818014)) (.spT (.lf 13290315 24501234) (.lf 17183437 31616251)))) (.spC (.spC (.spT (.lf 13104775 24227630) (.lf 17116441 31448628)) (.spT (.lf 13053684 24055589) (.lf 17049710 31248436))) (.spC (.spT (.lf 13002792 23917454) (.lf 16983239 31082258)) (.spT (.spC (.lf 12952099 23746753) (.lf 12952099 23746753)) (.lf 16917027 30883624)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B10_sub_35_p0 c4_B10_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B10_sub_35_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) c4_B10_sub_35_p3 c4_B10_sub_35_p4)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8310665 15977245) (.lf 10131097 19459809)) (.spT (.lf 8298533 15937959) (.lf 10116307 19415440))) (.lf 13748544 26402052)) (.spT (.spC (.spT (.lf 8282309 15892767) (.lf 10096529 19363449)) (.spT (.lf 8266180 15850371) (.lf 10076867 19314294))) (.lf 13708304 26314866))) (.spC (.spT (.spC (.spT (.lf 8250043 15811392) (.lf 10057195 19268553)) (.spT (.lf 8233945 15773984) (.lf 10037571 19224399))) (.lf 13681543 26221117)) (.spT (.spC (.spT (.lf 8221896 15733525) (.lf 10022882 19178891)) (.spT (.lf 8209846 15616318) (.lf 10008193 19134824))) (.lf 13654847 26127683)))) (.spC (.spC (.spT (.spC (.spT (.lf 8115945 15577868) (.lf 9988855 19089575)) (.spT (.lf 8100062 15535871) (.lf 9969307 19040705))) (.lf 13628463 26048334)) (.spT (.spC (.spT (.lf 8084257 15496116) (.lf 9949855 18994112)) (.spT (.lf 8068406 15454201) (.lf 9930345 18945338))) (.lf 13601871 25968558))) (.spC (.spT (.spC (.spT (.lf 8052632 15410905) (.lf 9910931 18895216)) (.spT (.lf 8044721 15385120) (.lf 9901195 18866009))) (.lf 13575279 25875498)) (.spT (.spC (.spT (.lf 8029024 15345558) (.lf 9881876 18819655)) (.spT (.lf 8021129 15310107) (.lf 9872159 18780788))) (.lf 13548790 25796033))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8005584 15194382) (.lf 9853026 18735313)) (.spT (.lf 7989825 15152863) (.lf 9833630 18686824))) (.lf 13522531 25717566)) (.spT (.spC (.spT (.lf 7974235 15113679) (.lf 9814443 18640744)) (.spT (.lf 7958507 15081920) (.lf 9795085 18602028))) (.lf 13496146 25638410))) (.spC (.spT (.spC (.spT (.lf 7958675 15055213) (.lf 9795293 18575396)) (.spT (.lf 7942978 15013856) (.lf 9775973 18527096))) (.lf 13469812 25559408)) (.spT (.spC (.spT (.lf 7928396 14984616) (.lf 9758026 18491406)) (.spT (.lf 7912896 14943778) (.lf 9738948 18443713))) (.lf 13443529 25480560)))) (.spC (.spC (.spT (.spC (.spT (.lf 7904396 14907525) (.lf 9728488 18403700)) (.spT (.lf 7851149 14838665) (.lf 9709634 18365993))) (.lf 13430362 25414802)) (.spT (.spC (.spT (.lf 7843438 14805492) (.lf 9700097 18329355)) (.spT (.lf 7790405 14736877) (.lf 9681280 18291722))) (.lf 13404157 25336185))) (.spC (.spT (.spC (.spT (.lf 7782760 14698089) (.lf 9671780 18249445)) (.spT (.lf 7767648 14667424) (.lf 9652999 18211885))) (.lf 13378002 25270773)) (.spT (.spC (.spT (.lf 7756281 14638063) (.lf 9638873 18177337)) (.spT (.lf 7741191 14607443) (.lf 9620120 18139831))) (.lf 13358425 25198989)))))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 29278923 60389636) (.lf 29278923 60389636)) (.spC (.lf 28881728 58659002) (.lf 28881728 58659002))) (.spC (.spC (.lf 28546753 57317348) (.lf 28546753 57317348)) (.spC (.lf 28379813 56232237) (.lf 28379813 56232237)))) (.spC (.spC (.spC (.lf 28272602 55363031) (.lf 28272602 55363031)) (.spC (.lf 28217382 54672782) (.lf 28217382 54672782))) (.spC (.spC (.lf 28217490 54067193) (.lf 28217490 54067193)) (.spC (.lf 28217490 53571182) (.lf 28217490 53571182))))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 48749395 100925275) (.lf 48749395 100925275)) (.spC (.lf 48797002 99497070) (.lf 48797002 99497070))) (.spC (.spC (.lf 48939822 98400622) (.lf 48939822 98400622)) (.spC (.lf 49083481 97538669) (.lf 49083481 97538669)))) (.spC (.spC (.spC (.lf 49417765 96958162) (.lf 49417765 96958162)) (.spC (.lf 49659535 96474622) (.lf 49659535 96474622))) (.spC (.spC (.lf 49999342 96134149) (.lf 49999342 96134149)) (.spC (.lf 50342475 95889054) (.lf 50342475 95889054))))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 87589855 182468714) (.lf 87589855 182468714)) (.spC (.lf 88535379 181609148) (.lf 88535379 181609148))) (.spC (.spC (.lf 89362244 180954875) (.lf 89362244 180954875)) (.spC (.lf 90372235 180647486) (.lf 90372235 180647486)))) (.spC (.spC (.spC (.lf 91344587 180457769) (.lf 91344587 180457769)) (.spC (.lf 92331611 180457769) (.lf 92331611 180457769))) (.spC (.spC (.lf 93326422 180637051) (.lf 93326422 180637051)) (.spC (.lf 94426537 180820404) (.lf 94426537 180820404))))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 165900162 347063457) (.lf 165900162 347063457)) (.spC (.lf 170827890 347884745) (.lf 170827890 347884745))) (.spC (.spC (.lf 174545957 349053088) (.lf 175747355 349567973)) (.spC (.spT (.lf 151355971 293667690) (.lf 179384855 351126901)) (.spT (.lf 153141882 294757013) (.lf 181501490 352185219))))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 268773625 570521104) (.lf 318546519 682510115)) (.spT (.lf 276836983 573949794) (.lf 329629151 687259815))) (.spC (.spT (.lf 286984631 578227037) (.lf 340129933 692489437)) (.spT (.lf 293866132 581703340) (.lf 349905719 697882974)))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 525897480 1143563506) (.lf 623285902 1374861009)) (.spT (.lf 560391260 1163377775) (.lf 664167419 1396874134))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1027917647 2315897108) (.lf 1027917647 2315897108)) (.lf 1207095953 2777988527)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 14419083 27023749) (.lf 18094536 34091927)) (.spT (.lf 14334843 26800761) (.lf 17988823 33827645))) (.spC (.spT (.lf 14265093 26589759) (.lf 17901293 33582452)) (.spT (.lf 14056470 26240601) (.lf 17814140 33338423)))) (.spC (.spC (.spT (.lf 13987922 26032212) (.lf 17727267 33095420)) (.spT (.lf 13850845 25773109) (.lf 17640877 32870806))) (.spC (.spT (.lf 13714967 25515851) (.lf 17555158 32647634)) (.spT (.lf 13661497 25321222) (.lf 17486716 32425200))))) (.spC (.spC (.spC (.spT (.lf 13582806 25143974) (.lf 17385991 32207033)) (.spT (.lf 13462202 24900516) (.lf 17318209 32003688))) (.spC (.spT (.lf 13342332 24675149) (.lf 17250692 31818014)) (.spT (.lf 13290315 24501234) (.lf 17183437 31616251)))) (.spC (.spC (.spT (.lf 13104775 24227630) (.lf 17116441 31448628)) (.spT (.lf 13053684 24055589) (.lf 17049710 31248436))) (.spC (.spT (.lf 13002792 23917454) (.lf 16983239 31082258)) (.spT (.spC (.lf 12952099 23746753) (.lf 12952099 23746753)) (.lf 16917027 30883624)))))) = true) :=
  ⟨c4_B10_sub_26, c4_B10_sub_27, c4_B10_sub_28, c4_B10_sub_29, c4_B10_sub_30, c4_B10_sub_31, c4_B10_sub_32, c4_B10_sub_33, c4_B10_bot_s0_4, c4_B10_sub_35⟩
