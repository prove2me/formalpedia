-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:16.036751+00:00
-- url     : https://prove2.me/submissions/5d18650e-9902-4c7e-9e4e-9260a5f33d04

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

private theorem c4_B7_sub_39_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10155618 15269157) (.lf 12559605 18850607)) (.spT (.lf 10135974 15227498) (.lf 12535311 18802020))) (.lf 17305236 25981200)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10072247 15146583) (.lf 12516967 18764769)) (.spT (.lf 10111334 15156485) (.lf 12504838 18722318))) (.lf 17279911 25913668)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p2 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10037994 15083698) (.lf 12474400 18689580)) (.spT (.lf 10028248 15050866) (.lf 12462289 18653247))) (.lf 17254586 25846168)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p3 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10013573 15009845) (.lf 12444052 18606954)) (.spT (.lf 9994110 14980557) (.lf 12419865 18570674))) (.lf 17229336 25778833)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p4 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9969832 14944816) (.lf 12389694 18526211)) (.spT (.lf 9969832 14914626) (.lf 12389694 18496022))) (.lf 17204233 25711793)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p5 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9955242 14893434) (.lf 12371562 18469588)) (.spT (.lf 9935836 14852172) (.lf 12347446 18421356))) (.lf 17179056 25644654)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p6 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9921274 14821308) (.lf 12329350 18385261)) (.spT (.lf 9906741 14790408) (.lf 12311290 18349140))) (.lf 17153879 25585933)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p7 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9897081 14665484) (.lf 12299285 18316834)) (.spT (.lf 9877731 14636554) (.lf 12275239 18280766))) (.lf 17128776 25518991)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p8 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9863377 14606401) (.lf 12257400 18245316)) (.spT (.lf 9853716 14573949) (.lf 12245395 18209300))) (.lf 17103883 25461017)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p9 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9748529 14550154) (.lf 12233448 18181959)) (.spT (.lf 9824801 14521294) (.lf 12209461 18145978))) (.lf 17087196 25402613)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p10 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9762795 14478869) (.lf 12191588 18098246)) (.spT (.lf 9753205 14458472) (.lf 12179612 18074294))) (.lf 17062183 25344259)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p11 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9737259 14426357) (.lf 12159699 18036268)) (.spT (.lf 9680335 14352845) (.lf 12147871 18006696))) (.lf 17037201 25285969)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p12 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9661476 14326560) (.lf 12124205 17973293)) (.spT (.lf 9652059 14294663) (.lf 12112388 17937842))) (.lf 17020584 25227740)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p13 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9642638 14270798) (.lf 12100565 17910421)) (.spT (.lf 9628527 14199412) (.lf 12082857 17880908))) (.lf 17003970 25169593)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p14 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9614409 14167988) (.lf 12065140 17844086)) (.spT (.lf 9605011 14142097) (.lf 12053347 17814601))) (.lf 16987336 25119744)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_39_p15 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9595647 14116027) (.lf 12041596 17784951)) (.spT (.lf 9581570 14086080) (.lf 12023931 17749621))) (.lf 16962477 25061739)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_39 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10155618 15269157) (.lf 12559605 18850607)) (.spT (.lf 10135974 15227498) (.lf 12535311 18802020))) (.lf 17305236 25981200)) (.spT (.spC (.spT (.lf 10072247 15146583) (.lf 12516967 18764769)) (.spT (.lf 10111334 15156485) (.lf 12504838 18722318))) (.lf 17279911 25913668))) (.spC (.spT (.spC (.spT (.lf 10037994 15083698) (.lf 12474400 18689580)) (.spT (.lf 10028248 15050866) (.lf 12462289 18653247))) (.lf 17254586 25846168)) (.spT (.spC (.spT (.lf 10013573 15009845) (.lf 12444052 18606954)) (.spT (.lf 9994110 14980557) (.lf 12419865 18570674))) (.lf 17229336 25778833)))) (.spC (.spC (.spT (.spC (.spT (.lf 9969832 14944816) (.lf 12389694 18526211)) (.spT (.lf 9969832 14914626) (.lf 12389694 18496022))) (.lf 17204233 25711793)) (.spT (.spC (.spT (.lf 9955242 14893434) (.lf 12371562 18469588)) (.spT (.lf 9935836 14852172) (.lf 12347446 18421356))) (.lf 17179056 25644654))) (.spC (.spT (.spC (.spT (.lf 9921274 14821308) (.lf 12329350 18385261)) (.spT (.lf 9906741 14790408) (.lf 12311290 18349140))) (.lf 17153879 25585933)) (.spT (.spC (.spT (.lf 9897081 14665484) (.lf 12299285 18316834)) (.spT (.lf 9877731 14636554) (.lf 12275239 18280766))) (.lf 17128776 25518991))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9863377 14606401) (.lf 12257400 18245316)) (.spT (.lf 9853716 14573949) (.lf 12245395 18209300))) (.lf 17103883 25461017)) (.spT (.spC (.spT (.lf 9748529 14550154) (.lf 12233448 18181959)) (.spT (.lf 9824801 14521294) (.lf 12209461 18145978))) (.lf 17087196 25402613))) (.spC (.spT (.spC (.spT (.lf 9762795 14478869) (.lf 12191588 18098246)) (.spT (.lf 9753205 14458472) (.lf 12179612 18074294))) (.lf 17062183 25344259)) (.spT (.spC (.spT (.lf 9737259 14426357) (.lf 12159699 18036268)) (.spT (.lf 9680335 14352845) (.lf 12147871 18006696))) (.lf 17037201 25285969)))) (.spC (.spC (.spT (.spC (.spT (.lf 9661476 14326560) (.lf 12124205 17973293)) (.spT (.lf 9652059 14294663) (.lf 12112388 17937842))) (.lf 17020584 25227740)) (.spT (.spC (.spT (.lf 9642638 14270798) (.lf 12100565 17910421)) (.spT (.lf 9628527 14199412) (.lf 12082857 17880908))) (.lf 17003970 25169593))) (.spC (.spT (.spC (.spT (.lf 9614409 14167988) (.lf 12065140 17844086)) (.spT (.lf 9605011 14142097) (.lf 12053347 17814601))) (.lf 16987336 25119744)) (.spT (.spC (.spT (.lf 9595647 14116027) (.lf 12041596 17784951)) (.spT (.lf 9581570 14086080) (.lf 12023931 17749621))) (.lf 16962477 25061739)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p0 c4_B7_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p2 c4_B7_sub_39_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p4 c4_B7_sub_39_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p6 c4_B7_sub_39_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p8 c4_B7_sub_39_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p10 c4_B7_sub_39_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p12 c4_B7_sub_39_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B7_sub_39_p14 c4_B7_sub_39_p15))))

private theorem c4_B7_sub_40_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36726086 58902025) (.lf 36726086 58902025)) (.spC (.lf 36583183 58223235) (.lf 36583183 58223235))) (.spC (.spC (.lf 36405180 57583577) (.lf 36405180 57583577)) (.spC (.lf 36298628 57086336) (.lf 36298628 57086336)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_40_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36228525 56630270) (.lf 36228525 56630270)) (.spC (.lf 36193180 56241476) (.lf 36193180 56241476))) (.spC (.spC (.lf 36157801 55922542) (.lf 36157801 55922542)) (.spC (.lf 36157801 55604749) (.lf 36157801 55604749)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_40_p2 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36157525 55343710) (.lf 36157525 55343710)) (.spC (.lf 36192835 55114195) (.lf 36192835 55114195))) (.spC (.spC (.lf 36228284 54937091) (.lf 36228284 54937091)) (.spC (.lf 36299042 54760196) (.lf 36299042 54760196)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_40_p3 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36369351 54618470) (.lf 36369351 54618470)) (.spC (.lf 36440454 54511815) (.lf 36440454 54511815))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_40_p4 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36494008 54422640) (.lf 36494008 54422640)) (.spC (.lf 36547492 54369156) (.lf 36547492 54369156))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_40_p5 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36583148 54333500) (.lf 36583148 54333500)) (.spC (.spT (.lf 31755453 47002576) (.lf 36618900 54297748)) (.spT (.lf 31786479 46977559) (.lf 36654678 54279859)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_40 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36726086 58902025) (.lf 36726086 58902025)) (.spC (.lf 36583183 58223235) (.lf 36583183 58223235))) (.spC (.spC (.lf 36405180 57583577) (.lf 36405180 57583577)) (.spC (.lf 36298628 57086336) (.lf 36298628 57086336)))) (.spC (.spC (.spC (.lf 36228525 56630270) (.lf 36228525 56630270)) (.spC (.lf 36193180 56241476) (.lf 36193180 56241476))) (.spC (.spC (.lf 36157801 55922542) (.lf 36157801 55922542)) (.spC (.lf 36157801 55604749) (.lf 36157801 55604749))))) (.spC (.spC (.spC (.spC (.lf 36157525 55343710) (.lf 36157525 55343710)) (.spC (.lf 36192835 55114195) (.lf 36192835 55114195))) (.spC (.spC (.lf 36228284 54937091) (.lf 36228284 54937091)) (.spC (.lf 36299042 54760196) (.lf 36299042 54760196)))) (.spC (.spC (.spC (.lf 36369351 54618470) (.lf 36369351 54618470)) (.spC (.lf 36440454 54511815) (.lf 36440454 54511815))) (.spC (.spC (.spC (.lf 36494008 54422640) (.lf 36494008 54422640)) (.spC (.lf 36547492 54369156) (.lf 36547492 54369156))) (.spC (.spC (.lf 36583148 54333500) (.lf 36583148 54333500)) (.spC (.spT (.lf 31755453 47002576) (.lf 36618900 54297748)) (.spT (.lf 31786479 46977559) (.lf 36654678 54279859)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B7_sub_40_p0 c4_B7_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B7_sub_40_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B7_sub_40_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B7_sub_40_p4 c4_B7_sub_40_p5))))

private theorem c4_B7_sub_41_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 61702366 99278042) (.lf 61702366 99278042)) (.spC (.lf 61853080 98856043) (.lf 61853080 98856043))) (.spC (.spC (.lf 62035001 98492437) (.lf 62035001 98492437)) (.spC (.lf 62277562 98249876) (.lf 62277562 98249876)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_41_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 62458482 98005406) (.lf 62458482 98005406)) (.spC (.spT (.lf 53858846 83959487) (.lf 62672112 97913825)) (.spT (.lf 53964193 83870900) (.lf 62794698 97852532)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_41_p2 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54096447 83805746) (.lf 62948593 97821644)) (.spT (.lf 54202208 83716811) (.lf 63071660 97760111))) (.spC (.spT (.lf 54334538 83651729) (.lf 63225644 97729314)) (.spT (.lf 54467385 83586392) (.lf 63380230 97698397)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_41_p3 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54349916 83544882) (.lf 63532322 97690750)) (.spT (.lf 54482736 83510312) (.lf 63687581 97690750))) (.spC (.spT (.lf 54615842 83475668) (.lf 63843176 97690750)) (.spT (.lf 54749377 83440913) (.lf 63999271 97690750)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_41_p4 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54632698 83186512) (.lf 64155829 97721817)) (.spT (.lf 54766275 83150973) (.lf 64312690 97721817))) (.spC (.spT (.lf 54899982 83146895) (.lf 64469703 97753312)) (.spT (.lf 55034211 83142708) (.lf 64627331 97784837)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_41_p5 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55194273 83131286) (.lf 64815293 97816001)) (.spT (.lf 55356133 83627756) (.lf 65005367 97847680))) (.spC (.spT (.lf 55491492 83147433) (.lf 65164321 97911224)) (.spT (.lf 55627168 83653542) (.lf 65323647 97943089)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_41_p6 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55790675 83675521) (.lf 65515655 98007071)) (.spT (.lf 55954284 83697536) (.lf 65707783 98071113))) (.spC (.spT (.lf 56091106 83469509) (.lf 65868454 98135532)) (.spT (.lf 56228248 83465861) (.lf 66029502 98167742)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_41 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 61702366 99278042) (.lf 61702366 99278042)) (.spC (.lf 61853080 98856043) (.lf 61853080 98856043))) (.spC (.spC (.lf 62035001 98492437) (.lf 62035001 98492437)) (.spC (.lf 62277562 98249876) (.lf 62277562 98249876)))) (.spC (.spC (.spC (.lf 62458482 98005406) (.lf 62458482 98005406)) (.spC (.spT (.lf 53858846 83959487) (.lf 62672112 97913825)) (.spT (.lf 53964193 83870900) (.lf 62794698 97852532)))) (.spC (.spC (.spT (.lf 54096447 83805746) (.lf 62948593 97821644)) (.spT (.lf 54202208 83716811) (.lf 63071660 97760111))) (.spC (.spT (.lf 54334538 83651729) (.lf 63225644 97729314)) (.spT (.lf 54467385 83586392) (.lf 63380230 97698397)))))) (.spC (.spC (.spC (.spC (.spT (.lf 54349916 83544882) (.lf 63532322 97690750)) (.spT (.lf 54482736 83510312) (.lf 63687581 97690750))) (.spC (.spT (.lf 54615842 83475668) (.lf 63843176 97690750)) (.spT (.lf 54749377 83440913) (.lf 63999271 97690750)))) (.spC (.spC (.spT (.lf 54632698 83186512) (.lf 64155829 97721817)) (.spT (.lf 54766275 83150973) (.lf 64312690 97721817))) (.spC (.spT (.lf 54899982 83146895) (.lf 64469703 97753312)) (.spT (.lf 55034211 83142708) (.lf 64627331 97784837))))) (.spC (.spC (.spC (.spT (.lf 55194273 83131286) (.lf 64815293 97816001)) (.spT (.lf 55356133 83627756) (.lf 65005367 97847680))) (.spC (.spT (.lf 55491492 83147433) (.lf 65164321 97911224)) (.spT (.lf 55627168 83653542) (.lf 65323647 97943089)))) (.spC (.spC (.spT (.lf 55790675 83675521) (.lf 65515655 98007071)) (.spT (.lf 55954284 83697536) (.lf 65707783 98071113))) (.spC (.spT (.lf 56091106 83469509) (.lf 65868454 98135532)) (.spT (.lf 56228248 83465861) (.lf 66029502 98167742))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B7_sub_41_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B7_sub_41_p1 c4_B7_sub_41_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B7_sub_41_p3 c4_B7_sub_41_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B7_sub_41_p5 c4_B7_sub_41_p6)))

private theorem c4_B7_sub_42_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94865115 153548109) (.lf 111401236 180528096)) (.spT (.lf 95562311 153404405) (.lf 112219962 180582677))) (.spC (.spT (.lf 96266807 153368972) (.lf 113047260 180747605)) (.spT (.lf 96926815 153402707) (.lf 113822315 180969049)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_42_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97635031 153474523) (.lf 114653981 181242284)) (.spT (.lf 98400796 153537751) (.lf 115553228 181523298))) (.spC (.spT (.lf 98671510 153785102) (.lf 116405099 181976962)) (.spT (.lf 98986376 153906238) (.lf 117317186 182318994)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_42_p2 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99668060 154101035) (.lf 118125108 182709460)) (.spT (.lf 100914815 154804937) (.lf 119051579 183172696))) (.spC (.spT (.lf 101187667 155061891) (.lf 119926124 183638038)) (.spT (.lf 101881752 155335945) (.lf 120748744 184108106)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_42_p3 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102631431 155657900) (.lf 121637252 184641776)) (.spT (.lf 103335764 155935999) (.lf 122472017 185118785))) (.spC (.spT (.lf 104044253 156215388) (.lf 123311707 185598256)) (.spT (.lf 104809284 156603807) (.lf 124218411 186202725)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_42 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 94865115 153548109) (.lf 111401236 180528096)) (.spT (.lf 95562311 153404405) (.lf 112219962 180582677))) (.spC (.spT (.lf 96266807 153368972) (.lf 113047260 180747605)) (.spT (.lf 96926815 153402707) (.lf 113822315 180969049)))) (.spC (.spC (.spT (.lf 97635031 153474523) (.lf 114653981 181242284)) (.spT (.lf 98400796 153537751) (.lf 115553228 181523298))) (.spC (.spT (.lf 98671510 153785102) (.lf 116405099 181976962)) (.spT (.lf 98986376 153906238) (.lf 117317186 182318994))))) (.spC (.spC (.spC (.spT (.lf 99668060 154101035) (.lf 118125108 182709460)) (.spT (.lf 100914815 154804937) (.lf 119051579 183172696))) (.spC (.spT (.lf 101187667 155061891) (.lf 119926124 183638038)) (.spT (.lf 101881752 155335945) (.lf 120748744 184108106)))) (.spC (.spC (.spT (.lf 102631431 155657900) (.lf 121637252 184641776)) (.spT (.lf 103335764 155935999) (.lf 122472017 185118785))) (.spC (.spT (.lf 104044253 156215388) (.lf 123311707 185598256)) (.spT (.lf 104809284 156603807) (.lf 124218411 186202725)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B7_sub_42_p0 c4_B7_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B7_sub_42_p2 c4_B7_sub_42_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10155618 15269157) (.lf 12559605 18850607)) (.spT (.lf 10135974 15227498) (.lf 12535311 18802020))) (.lf 17305236 25981200)) (.spT (.spC (.spT (.lf 10072247 15146583) (.lf 12516967 18764769)) (.spT (.lf 10111334 15156485) (.lf 12504838 18722318))) (.lf 17279911 25913668))) (.spC (.spT (.spC (.spT (.lf 10037994 15083698) (.lf 12474400 18689580)) (.spT (.lf 10028248 15050866) (.lf 12462289 18653247))) (.lf 17254586 25846168)) (.spT (.spC (.spT (.lf 10013573 15009845) (.lf 12444052 18606954)) (.spT (.lf 9994110 14980557) (.lf 12419865 18570674))) (.lf 17229336 25778833)))) (.spC (.spC (.spT (.spC (.spT (.lf 9969832 14944816) (.lf 12389694 18526211)) (.spT (.lf 9969832 14914626) (.lf 12389694 18496022))) (.lf 17204233 25711793)) (.spT (.spC (.spT (.lf 9955242 14893434) (.lf 12371562 18469588)) (.spT (.lf 9935836 14852172) (.lf 12347446 18421356))) (.lf 17179056 25644654))) (.spC (.spT (.spC (.spT (.lf 9921274 14821308) (.lf 12329350 18385261)) (.spT (.lf 9906741 14790408) (.lf 12311290 18349140))) (.lf 17153879 25585933)) (.spT (.spC (.spT (.lf 9897081 14665484) (.lf 12299285 18316834)) (.spT (.lf 9877731 14636554) (.lf 12275239 18280766))) (.lf 17128776 25518991))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9863377 14606401) (.lf 12257400 18245316)) (.spT (.lf 9853716 14573949) (.lf 12245395 18209300))) (.lf 17103883 25461017)) (.spT (.spC (.spT (.lf 9748529 14550154) (.lf 12233448 18181959)) (.spT (.lf 9824801 14521294) (.lf 12209461 18145978))) (.lf 17087196 25402613))) (.spC (.spT (.spC (.spT (.lf 9762795 14478869) (.lf 12191588 18098246)) (.spT (.lf 9753205 14458472) (.lf 12179612 18074294))) (.lf 17062183 25344259)) (.spT (.spC (.spT (.lf 9737259 14426357) (.lf 12159699 18036268)) (.spT (.lf 9680335 14352845) (.lf 12147871 18006696))) (.lf 17037201 25285969)))) (.spC (.spC (.spT (.spC (.spT (.lf 9661476 14326560) (.lf 12124205 17973293)) (.spT (.lf 9652059 14294663) (.lf 12112388 17937842))) (.lf 17020584 25227740)) (.spT (.spC (.spT (.lf 9642638 14270798) (.lf 12100565 17910421)) (.spT (.lf 9628527 14199412) (.lf 12082857 17880908))) (.lf 17003970 25169593))) (.spC (.spT (.spC (.spT (.lf 9614409 14167988) (.lf 12065140 17844086)) (.spT (.lf 9605011 14142097) (.lf 12053347 17814601))) (.lf 16987336 25119744)) (.spT (.spC (.spT (.lf 9595647 14116027) (.lf 12041596 17784951)) (.spT (.lf 9581570 14086080) (.lf 12023931 17749621))) (.lf 16962477 25061739)))))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36726086 58902025) (.lf 36726086 58902025)) (.spC (.lf 36583183 58223235) (.lf 36583183 58223235))) (.spC (.spC (.lf 36405180 57583577) (.lf 36405180 57583577)) (.spC (.lf 36298628 57086336) (.lf 36298628 57086336)))) (.spC (.spC (.spC (.lf 36228525 56630270) (.lf 36228525 56630270)) (.spC (.lf 36193180 56241476) (.lf 36193180 56241476))) (.spC (.spC (.lf 36157801 55922542) (.lf 36157801 55922542)) (.spC (.lf 36157801 55604749) (.lf 36157801 55604749))))) (.spC (.spC (.spC (.spC (.lf 36157525 55343710) (.lf 36157525 55343710)) (.spC (.lf 36192835 55114195) (.lf 36192835 55114195))) (.spC (.spC (.lf 36228284 54937091) (.lf 36228284 54937091)) (.spC (.lf 36299042 54760196) (.lf 36299042 54760196)))) (.spC (.spC (.spC (.lf 36369351 54618470) (.lf 36369351 54618470)) (.spC (.lf 36440454 54511815) (.lf 36440454 54511815))) (.spC (.spC (.spC (.lf 36494008 54422640) (.lf 36494008 54422640)) (.spC (.lf 36547492 54369156) (.lf 36547492 54369156))) (.spC (.spC (.lf 36583148 54333500) (.lf 36583148 54333500)) (.spC (.spT (.lf 31755453 47002576) (.lf 36618900 54297748)) (.spT (.lf 31786479 46977559) (.lf 36654678 54279859)))))))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 61702366 99278042) (.lf 61702366 99278042)) (.spC (.lf 61853080 98856043) (.lf 61853080 98856043))) (.spC (.spC (.lf 62035001 98492437) (.lf 62035001 98492437)) (.spC (.lf 62277562 98249876) (.lf 62277562 98249876)))) (.spC (.spC (.spC (.lf 62458482 98005406) (.lf 62458482 98005406)) (.spC (.spT (.lf 53858846 83959487) (.lf 62672112 97913825)) (.spT (.lf 53964193 83870900) (.lf 62794698 97852532)))) (.spC (.spC (.spT (.lf 54096447 83805746) (.lf 62948593 97821644)) (.spT (.lf 54202208 83716811) (.lf 63071660 97760111))) (.spC (.spT (.lf 54334538 83651729) (.lf 63225644 97729314)) (.spT (.lf 54467385 83586392) (.lf 63380230 97698397)))))) (.spC (.spC (.spC (.spC (.spT (.lf 54349916 83544882) (.lf 63532322 97690750)) (.spT (.lf 54482736 83510312) (.lf 63687581 97690750))) (.spC (.spT (.lf 54615842 83475668) (.lf 63843176 97690750)) (.spT (.lf 54749377 83440913) (.lf 63999271 97690750)))) (.spC (.spC (.spT (.lf 54632698 83186512) (.lf 64155829 97721817)) (.spT (.lf 54766275 83150973) (.lf 64312690 97721817))) (.spC (.spT (.lf 54899982 83146895) (.lf 64469703 97753312)) (.spT (.lf 55034211 83142708) (.lf 64627331 97784837))))) (.spC (.spC (.spC (.spT (.lf 55194273 83131286) (.lf 64815293 97816001)) (.spT (.lf 55356133 83627756) (.lf 65005367 97847680))) (.spC (.spT (.lf 55491492 83147433) (.lf 65164321 97911224)) (.spT (.lf 55627168 83653542) (.lf 65323647 97943089)))) (.spC (.spC (.spT (.lf 55790675 83675521) (.lf 65515655 98007071)) (.spT (.lf 55954284 83697536) (.lf 65707783 98071113))) (.spC (.spT (.lf 56091106 83469509) (.lf 65868454 98135532)) (.spT (.lf 56228248 83465861) (.lf 66029502 98167742))))))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 94865115 153548109) (.lf 111401236 180528096)) (.spT (.lf 95562311 153404405) (.lf 112219962 180582677))) (.spC (.spT (.lf 96266807 153368972) (.lf 113047260 180747605)) (.spT (.lf 96926815 153402707) (.lf 113822315 180969049)))) (.spC (.spC (.spT (.lf 97635031 153474523) (.lf 114653981 181242284)) (.spT (.lf 98400796 153537751) (.lf 115553228 181523298))) (.spC (.spT (.lf 98671510 153785102) (.lf 116405099 181976962)) (.spT (.lf 98986376 153906238) (.lf 117317186 182318994))))) (.spC (.spC (.spC (.spT (.lf 99668060 154101035) (.lf 118125108 182709460)) (.spT (.lf 100914815 154804937) (.lf 119051579 183172696))) (.spC (.spT (.lf 101187667 155061891) (.lf 119926124 183638038)) (.spT (.lf 101881752 155335945) (.lf 120748744 184108106)))) (.spC (.spC (.spT (.lf 102631431 155657900) (.lf 121637252 184641776)) (.spT (.lf 103335764 155935999) (.lf 122472017 185118785))) (.spC (.spT (.lf 104044253 156215388) (.lf 123311707 185598256)) (.spT (.lf 104809284 156603807) (.lf 124218411 186202725)))))) = true) :=
  ⟨c4_B7_sub_39, c4_B7_sub_40, c4_B7_sub_41, c4_B7_sub_42⟩
