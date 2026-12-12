-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:35.28846+00:00
-- url     : https://prove2.me/submissions/0f3ec9fd-fb47-4593-891f-0339c9d79090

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

private theorem c4_B0b_sub_82_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33112412 33112412) (.lf 35530367 36086469)) (.spT (.lf 33103285 33103285) (.lf 35513027 36086469))) (.lf 46609094 46609094)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33094382 33094382) (.lf 35513027 36076025)) (.spT (.lf 33085702 33085702) (.lf 35513027 36076025))) (.lf 46615823 46615823)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33077241 33077241) (.lf 35495687 36058685)) (.spT (.lf 33068996 33068996) (.lf 35495687 36058685))) (.lf 46623351 46623351)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33060964 33060964) (.lf 35502428 36058646)) (.spT (.lf 33053143 33053143) (.lf 35485126 36041345))) (.lf 46631656 46631656)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33045530 33045530) (.lf 35485126 36041345)) (.spT (.lf 33038121 33038121) (.lf 35485126 36041345))) (.lf 46640716 46640716)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33030914 33030914) (.lf 35467825 36024043)) (.spT (.lf 33023907 33023907) (.lf 35467825 36024043))) (.lf 46650511 46650511)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33017097 33017097) (.lf 35467825 36024043)) (.spT (.lf 33010482 33010482) (.lf 35467825 36024043))) (.lf 46661022 46661022)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33004058 33004058) (.lf 35467825 36006742)) (.spT (.lf 32997823 32997823) (.lf 35467825 36006742))) (.lf 46672227 46672227)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32991775 32991775) (.lf 35467817 36006743)) (.spT (.lf 32985912 32985912) (.lf 35467817 36006743))) (.lf 46684110 46684110)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32980231 32980231) (.lf 35450524 36004036)) (.spT (.lf 32974730 32974730) (.lf 35450524 36004036))) (.lf 46696651 46696651)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32969406 32969406) (.lf 35433214 35986727)) (.spT (.lf 32964258 32964258) (.lf 35433214 35986727))) (.lf 46709834 46709834)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32959283 32959283) (.lf 35433214 35986727)) (.spT (.lf 32954478 32954478) (.lf 35433214 35986727))) (.lf 46723642 46723642)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32949843 32949843) (.lf 35433205 35986718)) (.spT (.lf 32945374 32945374) (.lf 35433205 35986718))) (.lf 46738058 46738058)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32941070 32941070) (.lf 35411510 35976044)) (.spT (.lf 32936929 32936929) (.lf 35411510 35976044))) (.lf 46753067 46753067)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p14 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32932948 32932948) (.lf 35411510 35976044)) (.spT (.lf 32929125 32929125) (.lf 35411510 35976044))) (.lf 46768653 46768653)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_82_p15 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 32925460 32925460) (.lf 35411510 35976044)) (.spT (.lf 32921949 32921949) (.lf 35411510 35976044))) (.lf 46784803 46784803)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_82 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33112412 33112412) (.lf 35530367 36086469)) (.spT (.lf 33103285 33103285) (.lf 35513027 36086469))) (.lf 46609094 46609094)) (.spT (.spC (.spT (.lf 33094382 33094382) (.lf 35513027 36076025)) (.spT (.lf 33085702 33085702) (.lf 35513027 36076025))) (.lf 46615823 46615823))) (.spC (.spT (.spC (.spT (.lf 33077241 33077241) (.lf 35495687 36058685)) (.spT (.lf 33068996 33068996) (.lf 35495687 36058685))) (.lf 46623351 46623351)) (.spT (.spC (.spT (.lf 33060964 33060964) (.lf 35502428 36058646)) (.spT (.lf 33053143 33053143) (.lf 35485126 36041345))) (.lf 46631656 46631656)))) (.spC (.spC (.spT (.spC (.spT (.lf 33045530 33045530) (.lf 35485126 36041345)) (.spT (.lf 33038121 33038121) (.lf 35485126 36041345))) (.lf 46640716 46640716)) (.spT (.spC (.spT (.lf 33030914 33030914) (.lf 35467825 36024043)) (.spT (.lf 33023907 33023907) (.lf 35467825 36024043))) (.lf 46650511 46650511))) (.spC (.spT (.spC (.spT (.lf 33017097 33017097) (.lf 35467825 36024043)) (.spT (.lf 33010482 33010482) (.lf 35467825 36024043))) (.lf 46661022 46661022)) (.spT (.spC (.spT (.lf 33004058 33004058) (.lf 35467825 36006742)) (.spT (.lf 32997823 32997823) (.lf 35467825 36006742))) (.lf 46672227 46672227))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32991775 32991775) (.lf 35467817 36006743)) (.spT (.lf 32985912 32985912) (.lf 35467817 36006743))) (.lf 46684110 46684110)) (.spT (.spC (.spT (.lf 32980231 32980231) (.lf 35450524 36004036)) (.spT (.lf 32974730 32974730) (.lf 35450524 36004036))) (.lf 46696651 46696651))) (.spC (.spT (.spC (.spT (.lf 32969406 32969406) (.lf 35433214 35986727)) (.spT (.lf 32964258 32964258) (.lf 35433214 35986727))) (.lf 46709834 46709834)) (.spT (.spC (.spT (.lf 32959283 32959283) (.lf 35433214 35986727)) (.spT (.lf 32954478 32954478) (.lf 35433214 35986727))) (.lf 46723642 46723642)))) (.spC (.spC (.spT (.spC (.spT (.lf 32949843 32949843) (.lf 35433205 35986718)) (.spT (.lf 32945374 32945374) (.lf 35433205 35986718))) (.lf 46738058 46738058)) (.spT (.spC (.spT (.lf 32941070 32941070) (.lf 35411510 35976044)) (.spT (.lf 32936929 32936929) (.lf 35411510 35976044))) (.lf 46753067 46753067))) (.spC (.spT (.spC (.spT (.lf 32932948 32932948) (.lf 35411510 35976044)) (.spT (.lf 32929125 32929125) (.lf 35411510 35976044))) (.lf 46768653 46768653)) (.spT (.spC (.spT (.lf 32925460 32925460) (.lf 35411510 35976044)) (.spT (.lf 32921949 32921949) (.lf 35411510 35976044))) (.lf 46784803 46784803)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p0 c4_B0b_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p2 c4_B0b_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p4 c4_B0b_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p6 c4_B0b_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p8 c4_B0b_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p10 c4_B0b_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p12 c4_B0b_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B0b_sub_82_p14 c4_B0b_sub_82_p15))))

private theorem c4_B0b_sub_83_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57776348 57776348) (.lf 61888825 63411745)) (.spT (.lf 57709721 57709721) (.lf 61858636 63351366))) (.lf 82150464 82150464)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57647473 57647473) (.lf 61779199 63286355)) (.spT (.lf 57589396 57589396) (.lf 61779199 63256248))) (.lf 82149319 82149319)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57535300 57535300) (.lf 61718956 63196202)) (.spT (.lf 57485000 57485000) (.lf 61688864 63166110))) (.lf 82162814 82162814)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57438327 57438327) (.lf 61658742 63106091)) (.spT (.lf 57395119 57395119) (.lf 61628665 63076014))) (.lf 82189573 82189573)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57355224 57355224) (.lf 61598587 63041173)) (.spT (.lf 57318497 57318497) (.lf 61598587 63041173))) (.lf 82228376 82228376)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57284804 57284804) (.lf 61579306 62991891)) (.spT (.lf 57254016 57254016) (.lf 61549281 62991891))) (.lf 82278141 82278141)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57226011 57226011) (.lf 61549281 62942549)) (.spT (.lf 57200674 57200674) (.lf 61519257 62942549))) (.lf 82337903 82337903)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57177897 57177897) (.lf 61529626 62937402)) (.spT (.lf 57157575 57157575) (.lf 61499655 62907431))) (.lf 82406802 82406802)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57139611 57139611) (.lf 61499391 62907023)) (.spT (.lf 57123912 57123912) (.lf 61499391 62907023))) (.lf 82484064 82484064)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57110389 57110389) (.lf 61499435 62906887)) (.spT (.lf 57098958 57098958) (.lf 61499435 62876887))) (.lf 82568998 82568998)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57089539 57089539) (.lf 61499435 62901646)) (.spT (.lf 57082056 57082056) (.lf 61529464 62901646))) (.lf 82660979 82660979)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57076437 57076437) (.lf 61529464 62901285)) (.spT (.lf 57072613 57072613) (.lf 61529464 62901285))) (.lf 82759446 82759446)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57070517 57070517) (.lf 61529421 62931168)) (.spT (.lf 57070087 57070087) (.lf 61529421 62931168))) (.lf 82863888 82863888)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57071263 57071263) (.lf 61569726 62941244)) (.spT (.lf 57073988 57073988) (.lf 61569726 62941244))) (.lf 82973845 82973845)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p14 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57078207 57078207) (.lf 61609548 62945700)) (.spT (.lf 57083869 57083869) (.lf 61639558 62945700))) (.lf 83088899 83088899)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_83_p15 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57090922 57090922) (.lf 61639704 62975494)) (.spT (.lf 57099320 57099320) (.lf 61669743 63005533))) (.lf 83208668 83208668)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_83 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57776348 57776348) (.lf 61888825 63411745)) (.spT (.lf 57709721 57709721) (.lf 61858636 63351366))) (.lf 82150464 82150464)) (.spT (.spC (.spT (.lf 57647473 57647473) (.lf 61779199 63286355)) (.spT (.lf 57589396 57589396) (.lf 61779199 63256248))) (.lf 82149319 82149319))) (.spC (.spT (.spC (.spT (.lf 57535300 57535300) (.lf 61718956 63196202)) (.spT (.lf 57485000 57485000) (.lf 61688864 63166110))) (.lf 82162814 82162814)) (.spT (.spC (.spT (.lf 57438327 57438327) (.lf 61658742 63106091)) (.spT (.lf 57395119 57395119) (.lf 61628665 63076014))) (.lf 82189573 82189573)))) (.spC (.spC (.spT (.spC (.spT (.lf 57355224 57355224) (.lf 61598587 63041173)) (.spT (.lf 57318497 57318497) (.lf 61598587 63041173))) (.lf 82228376 82228376)) (.spT (.spC (.spT (.lf 57284804 57284804) (.lf 61579306 62991891)) (.spT (.lf 57254016 57254016) (.lf 61549281 62991891))) (.lf 82278141 82278141))) (.spC (.spT (.spC (.spT (.lf 57226011 57226011) (.lf 61549281 62942549)) (.spT (.lf 57200674 57200674) (.lf 61519257 62942549))) (.lf 82337903 82337903)) (.spT (.spC (.spT (.lf 57177897 57177897) (.lf 61529626 62937402)) (.spT (.lf 57157575 57157575) (.lf 61499655 62907431))) (.lf 82406802 82406802))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57139611 57139611) (.lf 61499391 62907023)) (.spT (.lf 57123912 57123912) (.lf 61499391 62907023))) (.lf 82484064 82484064)) (.spT (.spC (.spT (.lf 57110389 57110389) (.lf 61499435 62906887)) (.spT (.lf 57098958 57098958) (.lf 61499435 62876887))) (.lf 82568998 82568998))) (.spC (.spT (.spC (.spT (.lf 57089539 57089539) (.lf 61499435 62901646)) (.spT (.lf 57082056 57082056) (.lf 61529464 62901646))) (.lf 82660979 82660979)) (.spT (.spC (.spT (.lf 57076437 57076437) (.lf 61529464 62901285)) (.spT (.lf 57072613 57072613) (.lf 61529464 62901285))) (.lf 82759446 82759446)))) (.spC (.spC (.spT (.spC (.spT (.lf 57070517 57070517) (.lf 61529421 62931168)) (.spT (.lf 57070087 57070087) (.lf 61529421 62931168))) (.lf 82863888 82863888)) (.spT (.spC (.spT (.lf 57071263 57071263) (.lf 61569726 62941244)) (.spT (.lf 57073988 57073988) (.lf 61569726 62941244))) (.lf 82973845 82973845))) (.spC (.spT (.spC (.spT (.lf 57078207 57078207) (.lf 61609548 62945700)) (.spT (.lf 57083869 57083869) (.lf 61639558 62945700))) (.lf 83088899 83088899)) (.spT (.spC (.spT (.lf 57090922 57090922) (.lf 61639704 62975494)) (.spT (.lf 57099320 57099320) (.lf 61669743 63005533))) (.lf 83208668 83208668)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p0 c4_B0b_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p2 c4_B0b_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p4 c4_B0b_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p6 c4_B0b_sub_83_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p8 c4_B0b_sub_83_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p10 c4_B0b_sub_83_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p12 c4_B0b_sub_83_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) c4_B0b_sub_83_p14 c4_B0b_sub_83_p15))))

private theorem c4_B0b_sub_84_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57109018 57109018) (.lf 61666101 63002301)) (.spT (.lf 57119970 57119970) (.lf 61696168 63032368))) (.lf 83332807 83332807)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57132136 57132136) (.lf 61726410 63062066)) (.spT (.lf 57145475 57145475) (.lf 61756521 63092176))) (.lf 83460998 83460998)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57159948 57159948) (.lf 61786778 63116811)) (.spT (.lf 57175520 57175520) (.lf 61786778 63116811))) (.lf 83592952 83592952)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57192155 57192155) (.lf 61847132 63146464)) (.spT (.lf 57209818 57209818) (.lf 61847132 63176663))) (.lf 83728405 83728405)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57228478 57228478) (.lf 61907707 63206467)) (.spT (.lf 57248102 57248102) (.lf 61937935 63236695))) (.lf 83867114 83867114)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57268662 57268662) (.lf 61968208 63266421)) (.spT (.lf 57290128 57290128) (.lf 61998481 63296693))) (.lf 84008855 84008855)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57312472 57312472) (.lf 62028621 63356637)) (.spT (.lf 57335667 57335667) (.lf 62058938 63356637))) (.lf 84153423 84153423)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57359689 57359689) (.lf 62119572 63386361)) (.spT (.lf 57384513 57384513) (.lf 62119572 63447084))) (.lf 84300630 84300630)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57410113 57410113) (.lf 62159477 63451258)) (.spT (.lf 57436469 57436469) (.lf 62189828 63481609))) (.lf 84450301 84450301)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57463558 57463558) (.lf 62229430 63520844)) (.spT (.lf 57491358 57491358) (.lf 62290083 63581497))) (.lf 84602277 84602277)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57519849 57519849) (.lf 62320765 63611602)) (.spT (.lf 57549011 57549011) (.lf 62381506 63672344))) (.lf 84756408 84756408)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57578826 57578826) (.lf 62402762 63671846)) (.spT (.lf 57609275 57609275) (.lf 62433262 63702345))) (.lf 84912558 84912558)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57640341 57640341) (.lf 62494144 63762689)) (.spT (.lf 57672006 57672006) (.lf 62524688 63793233))) (.lf 85070600 85070600)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57704253 57704253) (.lf 62555188 63823193)) (.spT (.lf 57737068 57737068) (.lf 62616367 63884371))) (.lf 85230415 85230415)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p14 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57770434 57770434) (.lf 62656375 63914260)) (.spT (.lf 57804337 57804337) (.lf 62686954 63944839))) (.lf 85391894 85391894)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_84_p15 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57838762 57838762) (.lf 62748202 64005531)) (.spT (.lf 57873696 57873696) (.lf 62778825 64036155))) (.lf 85554937 85554937)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_84 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57109018 57109018) (.lf 61666101 63002301)) (.spT (.lf 57119970 57119970) (.lf 61696168 63032368))) (.lf 83332807 83332807)) (.spT (.spC (.spT (.lf 57132136 57132136) (.lf 61726410 63062066)) (.spT (.lf 57145475 57145475) (.lf 61756521 63092176))) (.lf 83460998 83460998))) (.spC (.spT (.spC (.spT (.lf 57159948 57159948) (.lf 61786778 63116811)) (.spT (.lf 57175520 57175520) (.lf 61786778 63116811))) (.lf 83592952 83592952)) (.spT (.spC (.spT (.lf 57192155 57192155) (.lf 61847132 63146464)) (.spT (.lf 57209818 57209818) (.lf 61847132 63176663))) (.lf 83728405 83728405)))) (.spC (.spC (.spT (.spC (.spT (.lf 57228478 57228478) (.lf 61907707 63206467)) (.spT (.lf 57248102 57248102) (.lf 61937935 63236695))) (.lf 83867114 83867114)) (.spT (.spC (.spT (.lf 57268662 57268662) (.lf 61968208 63266421)) (.spT (.lf 57290128 57290128) (.lf 61998481 63296693))) (.lf 84008855 84008855))) (.spC (.spT (.spC (.spT (.lf 57312472 57312472) (.lf 62028621 63356637)) (.spT (.lf 57335667 57335667) (.lf 62058938 63356637))) (.lf 84153423 84153423)) (.spT (.spC (.spT (.lf 57359689 57359689) (.lf 62119572 63386361)) (.spT (.lf 57384513 57384513) (.lf 62119572 63447084))) (.lf 84300630 84300630))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57410113 57410113) (.lf 62159477 63451258)) (.spT (.lf 57436469 57436469) (.lf 62189828 63481609))) (.lf 84450301 84450301)) (.spT (.spC (.spT (.lf 57463558 57463558) (.lf 62229430 63520844)) (.spT (.lf 57491358 57491358) (.lf 62290083 63581497))) (.lf 84602277 84602277))) (.spC (.spT (.spC (.spT (.lf 57519849 57519849) (.lf 62320765 63611602)) (.spT (.lf 57549011 57549011) (.lf 62381506 63672344))) (.lf 84756408 84756408)) (.spT (.spC (.spT (.lf 57578826 57578826) (.lf 62402762 63671846)) (.spT (.lf 57609275 57609275) (.lf 62433262 63702345))) (.lf 84912558 84912558)))) (.spC (.spC (.spT (.spC (.spT (.lf 57640341 57640341) (.lf 62494144 63762689)) (.spT (.lf 57672006 57672006) (.lf 62524688 63793233))) (.lf 85070600 85070600)) (.spT (.spC (.spT (.lf 57704253 57704253) (.lf 62555188 63823193)) (.spT (.lf 57737068 57737068) (.lf 62616367 63884371))) (.lf 85230415 85230415))) (.spC (.spT (.spC (.spT (.lf 57770434 57770434) (.lf 62656375 63914260)) (.spT (.lf 57804337 57804337) (.lf 62686954 63944839))) (.lf 85391894 85391894)) (.spT (.spC (.spT (.lf 57838762 57838762) (.lf 62748202 64005531)) (.spT (.lf 57873696 57873696) (.lf 62778825 64036155))) (.lf 85554937 85554937)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p0 c4_B0b_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p2 c4_B0b_sub_84_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p4 c4_B0b_sub_84_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p6 c4_B0b_sub_84_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p8 c4_B0b_sub_84_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p10 c4_B0b_sub_84_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p12 c4_B0b_sub_84_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) c4_B0b_sub_84_p14 c4_B0b_sub_84_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33112412 33112412) (.lf 35530367 36086469)) (.spT (.lf 33103285 33103285) (.lf 35513027 36086469))) (.lf 46609094 46609094)) (.spT (.spC (.spT (.lf 33094382 33094382) (.lf 35513027 36076025)) (.spT (.lf 33085702 33085702) (.lf 35513027 36076025))) (.lf 46615823 46615823))) (.spC (.spT (.spC (.spT (.lf 33077241 33077241) (.lf 35495687 36058685)) (.spT (.lf 33068996 33068996) (.lf 35495687 36058685))) (.lf 46623351 46623351)) (.spT (.spC (.spT (.lf 33060964 33060964) (.lf 35502428 36058646)) (.spT (.lf 33053143 33053143) (.lf 35485126 36041345))) (.lf 46631656 46631656)))) (.spC (.spC (.spT (.spC (.spT (.lf 33045530 33045530) (.lf 35485126 36041345)) (.spT (.lf 33038121 33038121) (.lf 35485126 36041345))) (.lf 46640716 46640716)) (.spT (.spC (.spT (.lf 33030914 33030914) (.lf 35467825 36024043)) (.spT (.lf 33023907 33023907) (.lf 35467825 36024043))) (.lf 46650511 46650511))) (.spC (.spT (.spC (.spT (.lf 33017097 33017097) (.lf 35467825 36024043)) (.spT (.lf 33010482 33010482) (.lf 35467825 36024043))) (.lf 46661022 46661022)) (.spT (.spC (.spT (.lf 33004058 33004058) (.lf 35467825 36006742)) (.spT (.lf 32997823 32997823) (.lf 35467825 36006742))) (.lf 46672227 46672227))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 32991775 32991775) (.lf 35467817 36006743)) (.spT (.lf 32985912 32985912) (.lf 35467817 36006743))) (.lf 46684110 46684110)) (.spT (.spC (.spT (.lf 32980231 32980231) (.lf 35450524 36004036)) (.spT (.lf 32974730 32974730) (.lf 35450524 36004036))) (.lf 46696651 46696651))) (.spC (.spT (.spC (.spT (.lf 32969406 32969406) (.lf 35433214 35986727)) (.spT (.lf 32964258 32964258) (.lf 35433214 35986727))) (.lf 46709834 46709834)) (.spT (.spC (.spT (.lf 32959283 32959283) (.lf 35433214 35986727)) (.spT (.lf 32954478 32954478) (.lf 35433214 35986727))) (.lf 46723642 46723642)))) (.spC (.spC (.spT (.spC (.spT (.lf 32949843 32949843) (.lf 35433205 35986718)) (.spT (.lf 32945374 32945374) (.lf 35433205 35986718))) (.lf 46738058 46738058)) (.spT (.spC (.spT (.lf 32941070 32941070) (.lf 35411510 35976044)) (.spT (.lf 32936929 32936929) (.lf 35411510 35976044))) (.lf 46753067 46753067))) (.spC (.spT (.spC (.spT (.lf 32932948 32932948) (.lf 35411510 35976044)) (.spT (.lf 32929125 32929125) (.lf 35411510 35976044))) (.lf 46768653 46768653)) (.spT (.spC (.spT (.lf 32925460 32925460) (.lf 35411510 35976044)) (.spT (.lf 32921949 32921949) (.lf 35411510 35976044))) (.lf 46784803 46784803)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57776348 57776348) (.lf 61888825 63411745)) (.spT (.lf 57709721 57709721) (.lf 61858636 63351366))) (.lf 82150464 82150464)) (.spT (.spC (.spT (.lf 57647473 57647473) (.lf 61779199 63286355)) (.spT (.lf 57589396 57589396) (.lf 61779199 63256248))) (.lf 82149319 82149319))) (.spC (.spT (.spC (.spT (.lf 57535300 57535300) (.lf 61718956 63196202)) (.spT (.lf 57485000 57485000) (.lf 61688864 63166110))) (.lf 82162814 82162814)) (.spT (.spC (.spT (.lf 57438327 57438327) (.lf 61658742 63106091)) (.spT (.lf 57395119 57395119) (.lf 61628665 63076014))) (.lf 82189573 82189573)))) (.spC (.spC (.spT (.spC (.spT (.lf 57355224 57355224) (.lf 61598587 63041173)) (.spT (.lf 57318497 57318497) (.lf 61598587 63041173))) (.lf 82228376 82228376)) (.spT (.spC (.spT (.lf 57284804 57284804) (.lf 61579306 62991891)) (.spT (.lf 57254016 57254016) (.lf 61549281 62991891))) (.lf 82278141 82278141))) (.spC (.spT (.spC (.spT (.lf 57226011 57226011) (.lf 61549281 62942549)) (.spT (.lf 57200674 57200674) (.lf 61519257 62942549))) (.lf 82337903 82337903)) (.spT (.spC (.spT (.lf 57177897 57177897) (.lf 61529626 62937402)) (.spT (.lf 57157575 57157575) (.lf 61499655 62907431))) (.lf 82406802 82406802))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57139611 57139611) (.lf 61499391 62907023)) (.spT (.lf 57123912 57123912) (.lf 61499391 62907023))) (.lf 82484064 82484064)) (.spT (.spC (.spT (.lf 57110389 57110389) (.lf 61499435 62906887)) (.spT (.lf 57098958 57098958) (.lf 61499435 62876887))) (.lf 82568998 82568998))) (.spC (.spT (.spC (.spT (.lf 57089539 57089539) (.lf 61499435 62901646)) (.spT (.lf 57082056 57082056) (.lf 61529464 62901646))) (.lf 82660979 82660979)) (.spT (.spC (.spT (.lf 57076437 57076437) (.lf 61529464 62901285)) (.spT (.lf 57072613 57072613) (.lf 61529464 62901285))) (.lf 82759446 82759446)))) (.spC (.spC (.spT (.spC (.spT (.lf 57070517 57070517) (.lf 61529421 62931168)) (.spT (.lf 57070087 57070087) (.lf 61529421 62931168))) (.lf 82863888 82863888)) (.spT (.spC (.spT (.lf 57071263 57071263) (.lf 61569726 62941244)) (.spT (.lf 57073988 57073988) (.lf 61569726 62941244))) (.lf 82973845 82973845))) (.spC (.spT (.spC (.spT (.lf 57078207 57078207) (.lf 61609548 62945700)) (.spT (.lf 57083869 57083869) (.lf 61639558 62945700))) (.lf 83088899 83088899)) (.spT (.spC (.spT (.lf 57090922 57090922) (.lf 61639704 62975494)) (.spT (.lf 57099320 57099320) (.lf 61669743 63005533))) (.lf 83208668 83208668)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57109018 57109018) (.lf 61666101 63002301)) (.spT (.lf 57119970 57119970) (.lf 61696168 63032368))) (.lf 83332807 83332807)) (.spT (.spC (.spT (.lf 57132136 57132136) (.lf 61726410 63062066)) (.spT (.lf 57145475 57145475) (.lf 61756521 63092176))) (.lf 83460998 83460998))) (.spC (.spT (.spC (.spT (.lf 57159948 57159948) (.lf 61786778 63116811)) (.spT (.lf 57175520 57175520) (.lf 61786778 63116811))) (.lf 83592952 83592952)) (.spT (.spC (.spT (.lf 57192155 57192155) (.lf 61847132 63146464)) (.spT (.lf 57209818 57209818) (.lf 61847132 63176663))) (.lf 83728405 83728405)))) (.spC (.spC (.spT (.spC (.spT (.lf 57228478 57228478) (.lf 61907707 63206467)) (.spT (.lf 57248102 57248102) (.lf 61937935 63236695))) (.lf 83867114 83867114)) (.spT (.spC (.spT (.lf 57268662 57268662) (.lf 61968208 63266421)) (.spT (.lf 57290128 57290128) (.lf 61998481 63296693))) (.lf 84008855 84008855))) (.spC (.spT (.spC (.spT (.lf 57312472 57312472) (.lf 62028621 63356637)) (.spT (.lf 57335667 57335667) (.lf 62058938 63356637))) (.lf 84153423 84153423)) (.spT (.spC (.spT (.lf 57359689 57359689) (.lf 62119572 63386361)) (.spT (.lf 57384513 57384513) (.lf 62119572 63447084))) (.lf 84300630 84300630))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57410113 57410113) (.lf 62159477 63451258)) (.spT (.lf 57436469 57436469) (.lf 62189828 63481609))) (.lf 84450301 84450301)) (.spT (.spC (.spT (.lf 57463558 57463558) (.lf 62229430 63520844)) (.spT (.lf 57491358 57491358) (.lf 62290083 63581497))) (.lf 84602277 84602277))) (.spC (.spT (.spC (.spT (.lf 57519849 57519849) (.lf 62320765 63611602)) (.spT (.lf 57549011 57549011) (.lf 62381506 63672344))) (.lf 84756408 84756408)) (.spT (.spC (.spT (.lf 57578826 57578826) (.lf 62402762 63671846)) (.spT (.lf 57609275 57609275) (.lf 62433262 63702345))) (.lf 84912558 84912558)))) (.spC (.spC (.spT (.spC (.spT (.lf 57640341 57640341) (.lf 62494144 63762689)) (.spT (.lf 57672006 57672006) (.lf 62524688 63793233))) (.lf 85070600 85070600)) (.spT (.spC (.spT (.lf 57704253 57704253) (.lf 62555188 63823193)) (.spT (.lf 57737068 57737068) (.lf 62616367 63884371))) (.lf 85230415 85230415))) (.spC (.spT (.spC (.spT (.lf 57770434 57770434) (.lf 62656375 63914260)) (.spT (.lf 57804337 57804337) (.lf 62686954 63944839))) (.lf 85391894 85391894)) (.spT (.spC (.spT (.lf 57838762 57838762) (.lf 62748202 64005531)) (.spT (.lf 57873696 57873696) (.lf 62778825 64036155))) (.lf 85554937 85554937)))))) = true) :=
  ⟨c4_B0b_sub_82, c4_B0b_sub_83, c4_B0b_sub_84⟩
