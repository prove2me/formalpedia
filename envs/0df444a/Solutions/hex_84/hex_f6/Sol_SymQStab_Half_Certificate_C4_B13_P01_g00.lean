-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:50.28984+00:00
-- url     : https://prove2.me/submissions/81a81670-3472-4c2c-840e-09233bc9e6ec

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_36_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8734070 16255107) (.lf 10749625 20034272)) (.spT (.lf 8717177 16205238) (.lf 10728833 19977093))) (.lf 14811358 27609002)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8704444 16167766) (.lf 10713162 19934112)) (.spT (.lf 8691786 16126506) (.lf 10697583 19887375))) (.lf 14796894 27522216)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p2 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8599797 16007912) (.lf 10687126 19848598)) (.spT (.lf 8583098 15963490) (.lf 10666375 19796719))) (.lf 14782429 27450036)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p3 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8574700 15926780) (.lf 10655938 19756257)) (.spT (.lf 8558034 15892800) (.lf 10635227 19714835))) (.lf 14753614 27363589)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p4 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8549701 15852845) (.lf 10624871 19671159)) (.spT (.lf 8537214 15817040) (.lf 10609353 19629776))) (.lf 14739248 27291774)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p5 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8524718 15778805) (.lf 10593824 19585961)) (.spT (.lf 8516401 15741178) (.lf 10583489 19544619))) (.lf 14724854 27219805)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p6 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8425498 15711527) (.lf 10573174 19511261)) (.spT (.lf 8409042 15667321) (.lf 10552523 19459634))) (.lf 14710502 27147991)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p7 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8483207 15641130) (.lf 10542238 19429746)) (.spT (.lf 8474915 15603612) (.lf 10531933 19388526))) (.lf 14681799 27061880)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p8 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8462621 15562770) (.lf 10516655 19342193)) (.spT (.lf 8454332 15453490) (.lf 10506354 19311292))) (.lf 14674860 26991321)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p9 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8359993 15419334) (.lf 10490972 19271488)) (.spT (.lf 8425401 15375461) (.lf 10470401 19220061))) (.lf 14653374 26919701)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p10 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8335445 15356283) (.lf 10460166 19197125)) (.spT (.lf 8335445 15315182) (.lf 10460166 19156024))) (.lf 14639050 26848137)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p11 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8315011 15284621) (.lf 10434523 19116048)) (.spT (.lf 8306827 15247312) (.lf 10424253 19074967))) (.lf 14631909 26783868)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p12 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8297486 15214348) (.lf 10412532 19037700)) (.spT (.lf 8289399 15187629) (.lf 10402383 19007254))) (.lf 14617648 26719571)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p13 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8282143 15147851) (.lf 10393277 18964132)) (.spT (.lf 8274156 15040344) (.lf 10383255 18934065))) (.lf 14596246 26648231)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p14 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8270120 15009032) (.lf 10378190 18900853)) (.spT (.lf 8254155 14976475) (.lf 10358155 18860783))) (.lf 14589126 26591221)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_36_p15 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8246098 14943746) (.lf 10348044 18824263)) (.spT (.lf 8238123 14917476) (.lf 10338037 18794240))) (.lf 14574886 26527140)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_36 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8734070 16255107) (.lf 10749625 20034272)) (.spT (.lf 8717177 16205238) (.lf 10728833 19977093))) (.lf 14811358 27609002)) (.spT (.spC (.spT (.lf 8704444 16167766) (.lf 10713162 19934112)) (.spT (.lf 8691786 16126506) (.lf 10697583 19887375))) (.lf 14796894 27522216))) (.spC (.spT (.spC (.spT (.lf 8599797 16007912) (.lf 10687126 19848598)) (.spT (.lf 8583098 15963490) (.lf 10666375 19796719))) (.lf 14782429 27450036)) (.spT (.spC (.spT (.lf 8574700 15926780) (.lf 10655938 19756257)) (.spT (.lf 8558034 15892800) (.lf 10635227 19714835))) (.lf 14753614 27363589)))) (.spC (.spC (.spT (.spC (.spT (.lf 8549701 15852845) (.lf 10624871 19671159)) (.spT (.lf 8537214 15817040) (.lf 10609353 19629776))) (.lf 14739248 27291774)) (.spT (.spC (.spT (.lf 8524718 15778805) (.lf 10593824 19585961)) (.spT (.lf 8516401 15741178) (.lf 10583489 19544619))) (.lf 14724854 27219805))) (.spC (.spT (.spC (.spT (.lf 8425498 15711527) (.lf 10573174 19511261)) (.spT (.lf 8409042 15667321) (.lf 10552523 19459634))) (.lf 14710502 27147991)) (.spT (.spC (.spT (.lf 8483207 15641130) (.lf 10542238 19429746)) (.spT (.lf 8474915 15603612) (.lf 10531933 19388526))) (.lf 14681799 27061880))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8462621 15562770) (.lf 10516655 19342193)) (.spT (.lf 8454332 15453490) (.lf 10506354 19311292))) (.lf 14674860 26991321)) (.spT (.spC (.spT (.lf 8359993 15419334) (.lf 10490972 19271488)) (.spT (.lf 8425401 15375461) (.lf 10470401 19220061))) (.lf 14653374 26919701))) (.spC (.spT (.spC (.spT (.lf 8335445 15356283) (.lf 10460166 19197125)) (.spT (.lf 8335445 15315182) (.lf 10460166 19156024))) (.lf 14639050 26848137)) (.spT (.spC (.spT (.lf 8315011 15284621) (.lf 10434523 19116048)) (.spT (.lf 8306827 15247312) (.lf 10424253 19074967))) (.lf 14631909 26783868)))) (.spC (.spC (.spT (.spC (.spT (.lf 8297486 15214348) (.lf 10412532 19037700)) (.spT (.lf 8289399 15187629) (.lf 10402383 19007254))) (.lf 14617648 26719571)) (.spT (.spC (.spT (.lf 8282143 15147851) (.lf 10393277 18964132)) (.spT (.lf 8274156 15040344) (.lf 10383255 18934065))) (.lf 14596246 26648231))) (.spC (.spT (.spC (.spT (.lf 8270120 15009032) (.lf 10378190 18900853)) (.spT (.lf 8254155 14976475) (.lf 10358155 18860783))) (.lf 14589126 26591221)) (.spT (.spC (.spT (.lf 8246098 14943746) (.lf 10348044 18824263)) (.spT (.lf 8238123 14917476) (.lf 10338037 18794240))) (.lf 14574886 26527140)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p0 c4_B13_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p2 c4_B13_sub_36_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p4 c4_B13_sub_36_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p6 c4_B13_sub_36_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p8 c4_B13_sub_36_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p10 c4_B13_sub_36_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p12 c4_B13_sub_36_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B13_sub_36_p14 c4_B13_sub_36_p15))))

private theorem c4_B13_sub_37_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30963712 63539193) (.lf 30963712 63539193)) (.spC (.lf 30842996 62694180) (.lf 30842996 62694180))) (.spC (.spC (.lf 30782638 61970706) (.lf 30782638 61970706)) (.spC (.lf 30722632 61310649) (.lf 30722632 61310649)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_37_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 30708100 60473373) (.lf 30708100 60473373)) (.spC (.lf 30723101 59573282) (.lf 30723101 59573282))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_37_p2 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30870655 58916186) (.lf 30870655 58916186)) (.spC (.lf 30991480 58312063) (.lf 30991480 58312063))) (.spC (.spC (.lf 31204556 57884901) (.lf 31204556 57884901)) (.spC (.lf 31387753 57549039) (.lf 31387753 57549039)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_37 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 30963712 63539193) (.lf 30963712 63539193)) (.spC (.lf 30842996 62694180) (.lf 30842996 62694180))) (.spC (.spC (.lf 30782638 61970706) (.lf 30782638 61970706)) (.spC (.lf 30722632 61310649) (.lf 30722632 61310649)))) (.spC (.spC (.lf 30708100 60473373) (.lf 30708100 60473373)) (.spC (.lf 30723101 59573282) (.lf 30723101 59573282)))) (.spC (.spC (.spC (.lf 30870655 58916186) (.lf 30870655 58916186)) (.spC (.lf 30991480 58312063) (.lf 30991480 58312063))) (.spC (.spC (.lf 31204556 57884901) (.lf 31204556 57884901)) (.spC (.lf 31387753 57549039) (.lf 31387753 57549039))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B13_sub_37_p0 c4_B13_sub_37_p1) c4_B13_sub_37_p2)

private theorem c4_B13_sub_38_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 52159762 106734534) (.lf 52159762 106734534)) (.spC (.lf 52568057 105662758) (.lf 52568057 105662758))) (.spC (.spC (.lf 53187763 104989595) (.lf 53187763 104989595)) (.spC (.lf 53762483 104467122) (.lf 53762483 104467122)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_38_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 54390707 104085955) (.lf 54390707 104085955)) (.spC (.lf 55085283 103925668) (.lf 55085283 103925668))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_38_p2 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 55734675 103816749) (.lf 55734675 103816749)) (.spC (.lf 56308796 103843963) (.spC (.lf 56667451 103871552) (.lf 56667451 103871552)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_38 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 52159762 106734534) (.lf 52159762 106734534)) (.spC (.lf 52568057 105662758) (.lf 52568057 105662758))) (.spC (.spC (.lf 53187763 104989595) (.lf 53187763 104989595)) (.spC (.lf 53762483 104467122) (.lf 53762483 104467122)))) (.spC (.spC (.spC (.lf 54390707 104085955) (.lf 54390707 104085955)) (.spC (.lf 55085283 103925668) (.lf 55085283 103925668))) (.spC (.spC (.lf 55734675 103816749) (.lf 55734675 103816749)) (.spC (.lf 56308796 103843963) (.spC (.lf 56667451 103871552) (.lf 56667451 103871552)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B13_sub_38_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B13_sub_38_p1 c4_B13_sub_38_p2))

private theorem c4_B13_sub_39_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 94367858 194420019) (.lf 94367858 194420019)) (.spC (.lf 96039729 194234255) (.lf 96039729 194234255))) (.spC (.spC (.lf 97744839 194186153) (.lf 97744839 194186153)) (.spC (.lf 99476539 194426666) (.lf 99476539 194426666)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_39_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 101244868 194901410) (.lf 101244868 194901410)) (.spC (.spT (.lf 86429391 164788074) (.lf 102434834 195198415)) (.spT (.lf 87193502 164821091) (.lf 103340447 195500286)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_39_p2 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87967526 164951739) (.lf 104257808 195903276)) (.spT (.lf 88657467 164964516) (.lf 105075516 196158810))) (.spC (.spT (.lf 89351737 165907527) (.lf 105898355 196518770)) (.spT (.lf 90140909 165948934) (.lf 106833670 196830542)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_39 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 94367858 194420019) (.lf 94367858 194420019)) (.spC (.lf 96039729 194234255) (.lf 96039729 194234255))) (.spC (.spC (.lf 97744839 194186153) (.lf 97744839 194186153)) (.spC (.lf 99476539 194426666) (.lf 99476539 194426666)))) (.spC (.spC (.spC (.lf 101244868 194901410) (.lf 101244868 194901410)) (.spC (.spT (.lf 86429391 164788074) (.lf 102434834 195198415)) (.spT (.lf 87193502 164821091) (.lf 103340447 195500286)))) (.spC (.spC (.spT (.lf 87967526 164951739) (.lf 104257808 195903276)) (.spT (.lf 88657467 164964516) (.lf 105075516 196158810))) (.spC (.spT (.lf 89351737 165907527) (.lf 105898355 196518770)) (.spT (.lf 90140909 165948934) (.lf 106833670 196830542)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B13_sub_39_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B13_sub_39_p1 c4_B13_sub_39_p2))

private theorem c4_B13_sub_40_p0 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 150161933 311844635) (.lf 177969698 370936136)) (.spT (.lf 153574704 312619515) (.lf 182014464 372343011))) (.spC (.spT (.lf 157078878 314147634) (.lf 186167559 373779431)) (.spT (.lf 160177081 314807437) (.lf 189839503 375615403)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_40_p1 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 162746003 316169905) (.lf 193781287 377483515)) (.spT (.lf 165952820 317642804) (.lf 197599637 379392691))) (.spC (.spT (.lf 169849519 319997743) (.lf 201303133 381332291)) (.spT (.lf 173032103 320833714) (.lf 205075085 383317529)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_40 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 150161933 311844635) (.lf 177969698 370936136)) (.spT (.lf 153574704 312619515) (.lf 182014464 372343011))) (.spC (.spT (.lf 157078878 314147634) (.lf 186167559 373779431)) (.spT (.lf 160177081 314807437) (.lf 189839503 375615403)))) (.spC (.spC (.spT (.lf 162746003 316169905) (.lf 193781287 377483515)) (.spT (.lf 165952820 317642804) (.lf 197599637 379392691))) (.spC (.spT (.lf 169849519 319997743) (.lf 201303133 381332291)) (.spT (.lf 173032103 320833714) (.lf 205075085 383317529))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B13_sub_40_p0 c4_B13_sub_40_p1)

theorem c4_B13_sub_41 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 291231042 610156761) (.lf 346768125 730712867)) (.spT (.lf 306044543 617184234) (.lf 362719459 739035302))) (.spC (.spT (.lf 319570358 623471020) (.lf 378750054 747748382)) (.spT (.lf 331641604 630883189) (.lf 393056716 756784168)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_42 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 574131413 1220947787) (.lf 574131413 1220947787)) (.lf 680452045 1465485241)) (.spT (.lf 625686071 1249697754) (.lf 741553862 1498813504))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_43 :
    evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1123862986 2453815400) (.lf 1123862986 2453815400)) (.lf 1319765708 2917795532)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_4 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8734070 16255107) (.lf 10749625 20034272)) (.spT (.lf 8717177 16205238) (.lf 10728833 19977093))) (.lf 14811358 27609002)) (.spT (.spC (.spT (.lf 8704444 16167766) (.lf 10713162 19934112)) (.spT (.lf 8691786 16126506) (.lf 10697583 19887375))) (.lf 14796894 27522216))) (.spC (.spT (.spC (.spT (.lf 8599797 16007912) (.lf 10687126 19848598)) (.spT (.lf 8583098 15963490) (.lf 10666375 19796719))) (.lf 14782429 27450036)) (.spT (.spC (.spT (.lf 8574700 15926780) (.lf 10655938 19756257)) (.spT (.lf 8558034 15892800) (.lf 10635227 19714835))) (.lf 14753614 27363589)))) (.spC (.spC (.spT (.spC (.spT (.lf 8549701 15852845) (.lf 10624871 19671159)) (.spT (.lf 8537214 15817040) (.lf 10609353 19629776))) (.lf 14739248 27291774)) (.spT (.spC (.spT (.lf 8524718 15778805) (.lf 10593824 19585961)) (.spT (.lf 8516401 15741178) (.lf 10583489 19544619))) (.lf 14724854 27219805))) (.spC (.spT (.spC (.spT (.lf 8425498 15711527) (.lf 10573174 19511261)) (.spT (.lf 8409042 15667321) (.lf 10552523 19459634))) (.lf 14710502 27147991)) (.spT (.spC (.spT (.lf 8483207 15641130) (.lf 10542238 19429746)) (.spT (.lf 8474915 15603612) (.lf 10531933 19388526))) (.lf 14681799 27061880))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8462621 15562770) (.lf 10516655 19342193)) (.spT (.lf 8454332 15453490) (.lf 10506354 19311292))) (.lf 14674860 26991321)) (.spT (.spC (.spT (.lf 8359993 15419334) (.lf 10490972 19271488)) (.spT (.lf 8425401 15375461) (.lf 10470401 19220061))) (.lf 14653374 26919701))) (.spC (.spT (.spC (.spT (.lf 8335445 15356283) (.lf 10460166 19197125)) (.spT (.lf 8335445 15315182) (.lf 10460166 19156024))) (.lf 14639050 26848137)) (.spT (.spC (.spT (.lf 8315011 15284621) (.lf 10434523 19116048)) (.spT (.lf 8306827 15247312) (.lf 10424253 19074967))) (.lf 14631909 26783868)))) (.spC (.spC (.spT (.spC (.spT (.lf 8297486 15214348) (.lf 10412532 19037700)) (.spT (.lf 8289399 15187629) (.lf 10402383 19007254))) (.lf 14617648 26719571)) (.spT (.spC (.spT (.lf 8282143 15147851) (.lf 10393277 18964132)) (.spT (.lf 8274156 15040344) (.lf 10383255 18934065))) (.lf 14596246 26648231))) (.spC (.spT (.spC (.spT (.lf 8270120 15009032) (.lf 10378190 18900853)) (.spT (.lf 8254155 14976475) (.lf 10358155 18860783))) (.lf 14589126 26591221)) (.spT (.spC (.spT (.lf 8246098 14943746) (.lf 10348044 18824263)) (.spT (.lf 8238123 14917476) (.lf 10338037 18794240))) (.lf 14574886 26527140)))))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 30963712 63539193) (.lf 30963712 63539193)) (.spC (.lf 30842996 62694180) (.lf 30842996 62694180))) (.spC (.spC (.lf 30782638 61970706) (.lf 30782638 61970706)) (.spC (.lf 30722632 61310649) (.lf 30722632 61310649)))) (.spC (.spC (.lf 30708100 60473373) (.lf 30708100 60473373)) (.spC (.lf 30723101 59573282) (.lf 30723101 59573282)))) (.spC (.spC (.spC (.lf 30870655 58916186) (.lf 30870655 58916186)) (.spC (.lf 30991480 58312063) (.lf 30991480 58312063))) (.spC (.spC (.lf 31204556 57884901) (.lf 31204556 57884901)) (.spC (.lf 31387753 57549039) (.lf 31387753 57549039))))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 52159762 106734534) (.lf 52159762 106734534)) (.spC (.lf 52568057 105662758) (.lf 52568057 105662758))) (.spC (.spC (.lf 53187763 104989595) (.lf 53187763 104989595)) (.spC (.lf 53762483 104467122) (.lf 53762483 104467122)))) (.spC (.spC (.spC (.lf 54390707 104085955) (.lf 54390707 104085955)) (.spC (.lf 55085283 103925668) (.lf 55085283 103925668))) (.spC (.spC (.lf 55734675 103816749) (.lf 55734675 103816749)) (.spC (.lf 56308796 103843963) (.spC (.lf 56667451 103871552) (.lf 56667451 103871552)))))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 94367858 194420019) (.lf 94367858 194420019)) (.spC (.lf 96039729 194234255) (.lf 96039729 194234255))) (.spC (.spC (.lf 97744839 194186153) (.lf 97744839 194186153)) (.spC (.lf 99476539 194426666) (.lf 99476539 194426666)))) (.spC (.spC (.spC (.lf 101244868 194901410) (.lf 101244868 194901410)) (.spC (.spT (.lf 86429391 164788074) (.lf 102434834 195198415)) (.spT (.lf 87193502 164821091) (.lf 103340447 195500286)))) (.spC (.spC (.spT (.lf 87967526 164951739) (.lf 104257808 195903276)) (.spT (.lf 88657467 164964516) (.lf 105075516 196158810))) (.spC (.spT (.lf 89351737 165907527) (.lf 105898355 196518770)) (.spT (.lf 90140909 165948934) (.lf 106833670 196830542)))))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 150161933 311844635) (.lf 177969698 370936136)) (.spT (.lf 153574704 312619515) (.lf 182014464 372343011))) (.spC (.spT (.lf 157078878 314147634) (.lf 186167559 373779431)) (.spT (.lf 160177081 314807437) (.lf 189839503 375615403)))) (.spC (.spC (.spT (.lf 162746003 316169905) (.lf 193781287 377483515)) (.spT (.lf 165952820 317642804) (.lf 197599637 379392691))) (.spC (.spT (.lf 169849519 319997743) (.lf 201303133 381332291)) (.spT (.lf 173032103 320833714) (.lf 205075085 383317529))))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 291231042 610156761) (.lf 346768125 730712867)) (.spT (.lf 306044543 617184234) (.lf 362719459 739035302))) (.spC (.spT (.lf 319570358 623471020) (.lf 378750054 747748382)) (.spT (.lf 331641604 630883189) (.lf 393056716 756784168)))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 574131413 1220947787) (.lf 574131413 1220947787)) (.lf 680452045 1465485241)) (.spT (.lf 625686071 1249697754) (.lf 741553862 1498813504))) = true) ∧
    (evalC4Tree fn4_B13_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1123862986 2453815400) (.lf 1123862986 2453815400)) (.lf 1319765708 2917795532)) = true) :=
  ⟨c4_B13_sub_36, c4_B13_sub_37, c4_B13_sub_38, c4_B13_sub_39, c4_B13_sub_40, c4_B13_sub_41, c4_B13_sub_42, c4_B13_sub_43⟩
