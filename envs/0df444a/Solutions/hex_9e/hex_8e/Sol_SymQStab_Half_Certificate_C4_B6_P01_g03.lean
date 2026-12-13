-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:31.858071+00:00
-- url     : https://prove2.me/submissions/96787764-ccc4-494c-ae90-093dca549793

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_41_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 39097861 58208050) (.lf 39097861 58208050)) (.spC (.lf 38869441 57560860) (.lf 38869441 57560860))) (.spC (.spC (.lf 38718160 56993030) (.lf 38718160 56993030)) (.spC (.lf 38567212 56502449) (.lf 38567212 56502449)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 38474608 56093067) (.lf 38474608 56093067)) (.spC (.lf 38399535 55717705) (.lf 38399535 55717705))) (.spC (.spC (.lf 38361999 55398638) (.lf 38361999 55398638)) (.spC (.lf 38343277 55136526) (.lf 38343277 55136526)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38343277 54897880) (.lf 38343277 54897880)) (.spC (.spC (.lf 38361981 54748139) (.lf 38361981 54748139)) (.spC (.lf 38380722 54654436) (.lf 38380722 54654436)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38399554 54579171) (.lf 38399554 54579171)) (.spC (.lf 38418304 54485422) (.lf 38418304 54485422))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p4 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38418276 54410404) (.spT (.lf 33482261 47334846) (.lf 38437035 54391646))) (.spC (.spT (.lf 33498634 47237491) (.lf 38455831 54372850)) (.spT (.lf 33439845 47196452) (.lf 38474608 54335295)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p5 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33439510 47158747) (.lf 38474223 54297519)) (.spT (.lf 33455846 47136464) (.lf 38493019 54278724))) (.spC (.spT (.lf 33472166 47095408) (.lf 38511796 54241151)) (.spT (.lf 33488518 47073103) (.lf 38530609 54222338)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p6 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33504886 47031982) (.lf 38549442 54184710)) (.spT (.lf 33445917 47009666) (.lf 38568265 54165887))) (.spC (.spT (.lf 33462256 46987338) (.lf 38587106 54147055)) (.spT (.lf 33478595 46927299) (.lf 38605947 54128213)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p7 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33495078 46867045) (.lf 38624955 54109224)) (.spT (.lf 33511433 46901266) (.lf 38643814 54071505))) (.spC (.spT (.lf 33527804 46803372) (.lf 38662693 54052627)) (.spT (.lf 33544175 46780954) (.lf 38681571 54033748)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_41_p8 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33560562 46758514) (.lf 38700468 54014852)) (.spT (.lf 33576957 46754969) (.lf 38719374 54014852))) (.spC (.spT (.lf 33593336 46732540) (.lf 38738261 53995964)) (.spT (.lf 33474689 46706519) (.lf 38776110 53977040)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_41 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39097861 58208050) (.lf 39097861 58208050)) (.spC (.lf 38869441 57560860) (.lf 38869441 57560860))) (.spC (.spC (.lf 38718160 56993030) (.lf 38718160 56993030)) (.spC (.lf 38567212 56502449) (.lf 38567212 56502449)))) (.spC (.spC (.spC (.lf 38474608 56093067) (.lf 38474608 56093067)) (.spC (.lf 38399535 55717705) (.lf 38399535 55717705))) (.spC (.spC (.lf 38361999 55398638) (.lf 38361999 55398638)) (.spC (.lf 38343277 55136526) (.lf 38343277 55136526))))) (.spC (.spC (.spC (.spC (.lf 38343277 54897880) (.lf 38343277 54897880)) (.spC (.spC (.lf 38361981 54748139) (.lf 38361981 54748139)) (.spC (.lf 38380722 54654436) (.lf 38380722 54654436)))) (.spC (.spC (.spC (.lf 38399554 54579171) (.lf 38399554 54579171)) (.spC (.lf 38418304 54485422) (.lf 38418304 54485422))) (.spC (.spC (.lf 38418276 54410404) (.spT (.lf 33482261 47334846) (.lf 38437035 54391646))) (.spC (.spT (.lf 33498634 47237491) (.lf 38455831 54372850)) (.spT (.lf 33439845 47196452) (.lf 38474608 54335295)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33439510 47158747) (.lf 38474223 54297519)) (.spT (.lf 33455846 47136464) (.lf 38493019 54278724))) (.spC (.spT (.lf 33472166 47095408) (.lf 38511796 54241151)) (.spT (.lf 33488518 47073103) (.lf 38530609 54222338)))) (.spC (.spC (.spT (.lf 33504886 47031982) (.lf 38549442 54184710)) (.spT (.lf 33445917 47009666) (.lf 38568265 54165887))) (.spC (.spT (.lf 33462256 46987338) (.lf 38587106 54147055)) (.spT (.lf 33478595 46927299) (.lf 38605947 54128213))))) (.spC (.spC (.spC (.spT (.lf 33495078 46867045) (.lf 38624955 54109224)) (.spT (.lf 33511433 46901266) (.lf 38643814 54071505))) (.spC (.spT (.lf 33527804 46803372) (.lf 38662693 54052627)) (.spT (.lf 33544175 46780954) (.lf 38681571 54033748)))) (.spC (.spC (.spT (.lf 33560562 46758514) (.lf 38700468 54014852)) (.spT (.lf 33576957 46754969) (.lf 38719374 54014852))) (.spC (.spT (.lf 33593336 46732540) (.lf 38738261 53995964)) (.spT (.lf 33474689 46706519) (.lf 38776110 53977040)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B6_sub_41_p0 c4_B6_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B6_sub_41_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B6_sub_41_p3 c4_B6_sub_41_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B6_sub_41_p5 c4_B6_sub_41_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B6_sub_41_p7 c4_B6_sub_41_p8))))

private theorem c4_B6_sub_42_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 65665458 98152461) (.spT (.lf 56743117 84672886) (.lf 65729584 98024208))) (.spC (.spT (.lf 56770851 84505888) (.lf 65761710 97863735)) (.spT (.lf 56826318 84300081) (.lf 65825962 97670980)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56909466 84151950) (.lf 65922277 97542413)) (.spT (.lf 56965096 83881100) (.lf 65986717 97413533))) (.spC (.spT (.lf 56919390 83732228) (.lf 66083283 97284463)) (.spT (.lf 56901402 83511769) (.lf 66212541 97219834)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56984450 83394085) (.lf 66309178 97122157)) (.spT (.lf 57095857 83302428) (.lf 66438815 97057339))) (.spC (.spT (.lf 57179602 83217244) (.lf 66536265 96992330)) (.spT (.lf 57319338 83151060) (.lf 66698866 96959810)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57402879 83098064) (.lf 66796078 96926939)) (.spT (.lf 57543229 83064253) (.lf 66959394 96926939))) (.spC (.spT (.lf 57655728 83004423) (.lf 67090302 96894212)) (.spT (.lf 57505863 82977268) (.lf 67221466 96894212)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p4 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57642439 82937557) (.lf 67381116 96887554)) (.spT (.lf 57755077 82943215) (.lf 67512784 96920471))) (.spC (.spT (.lf 57896426 82909039) (.lf 67678014 96920503)) (.spT (.lf 58037913 82907876) (.lf 67843405 96953581)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p5 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58179568 82906641) (.lf 68008993 96986628)) (.spT (.lf 58293311 82912354) (.lf 68141953 97019868))) (.spC (.spT (.lf 58435629 82911119) (.lf 68308316 97053075)) (.spT (.lf 58578504 82943347) (.lf 68475329 97119880)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p6 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58721829 82940310) (.lf 68642868 97151529)) (.spT (.lf 58865403 82972696) (.lf 68810699 97218661))) (.spC (.spT (.lf 59009117 83005245) (.lf 68978694 97285991)) (.spT (.lf 58883287 82767683) (.lf 69147346 97353451)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_42_p7 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59026881 82799379) (.lf 69315971 97420716)) (.spT (.lf 59171201 83102848) (.lf 69485447 97488507))) (.spC (.spT (.lf 59344951 83128729) (.lf 69689483 97556629)) (.spT (.lf 59489977 83195654) (.lf 69859790 97658813)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_42 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 65665458 98152461) (.spT (.lf 56743117 84672886) (.lf 65729584 98024208))) (.spC (.spT (.lf 56770851 84505888) (.lf 65761710 97863735)) (.spT (.lf 56826318 84300081) (.lf 65825962 97670980)))) (.spC (.spC (.spT (.lf 56909466 84151950) (.lf 65922277 97542413)) (.spT (.lf 56965096 83881100) (.lf 65986717 97413533))) (.spC (.spT (.lf 56919390 83732228) (.lf 66083283 97284463)) (.spT (.lf 56901402 83511769) (.lf 66212541 97219834))))) (.spC (.spC (.spC (.spT (.lf 56984450 83394085) (.lf 66309178 97122157)) (.spT (.lf 57095857 83302428) (.lf 66438815 97057339))) (.spC (.spT (.lf 57179602 83217244) (.lf 66536265 96992330)) (.spT (.lf 57319338 83151060) (.lf 66698866 96959810)))) (.spC (.spC (.spT (.lf 57402879 83098064) (.lf 66796078 96926939)) (.spT (.lf 57543229 83064253) (.lf 66959394 96926939))) (.spC (.spT (.lf 57655728 83004423) (.lf 67090302 96894212)) (.spT (.lf 57505863 82977268) (.lf 67221466 96894212)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57642439 82937557) (.lf 67381116 96887554)) (.spT (.lf 57755077 82943215) (.lf 67512784 96920471))) (.spC (.spT (.lf 57896426 82909039) (.lf 67678014 96920503)) (.spT (.lf 58037913 82907876) (.lf 67843405 96953581)))) (.spC (.spC (.spT (.lf 58179568 82906641) (.lf 68008993 96986628)) (.spT (.lf 58293311 82912354) (.lf 68141953 97019868))) (.spC (.spT (.lf 58435629 82911119) (.lf 68308316 97053075)) (.spT (.lf 58578504 82943347) (.lf 68475329 97119880))))) (.spC (.spC (.spC (.spT (.lf 58721829 82940310) (.lf 68642868 97151529)) (.spT (.lf 58865403 82972696) (.lf 68810699 97218661))) (.spC (.spT (.lf 59009117 83005245) (.lf 68978694 97285991)) (.spT (.lf 58883287 82767683) (.lf 69147346 97353451)))) (.spC (.spC (.spT (.lf 59026881 82799379) (.lf 69315971 97420716)) (.spT (.lf 59171201 83102848) (.lf 69485447 97488507))) (.spC (.spT (.lf 59344951 83128729) (.lf 69689483 97556629)) (.spT (.lf 59489977 83195654) (.lf 69859790 97658813))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B6_sub_42_p0 c4_B6_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B6_sub_42_p2 c4_B6_sub_42_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B6_sub_42_p4 c4_B6_sub_42_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B6_sub_42_p6 c4_B6_sub_42_p7)))

private theorem c4_B6_sub_43_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100932123 151577638) (.lf 118525796 178431138)) (.spT (.lf 101624794 151625752) (.lf 119339208 178663542))) (.spC (.spT (.lf 102322525 151674235) (.lf 120158562 178897659)) (.spT (.lf 103024051 151722965) (.lf 120982372 179133033)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_43_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103730241 151890286) (.lf 121811659 179488240)) (.spT (.lf 104442115 152059158) (.lf 122647622 179846510))) (.spC (.spT (.lf 104727124 152335087) (.lf 123549049 180326668)) (.spT (.lf 105445487 152627351) (.lf 124396520 180810937)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_43_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106222342 153389108) (.lf 125312994 181290830)) (.spT (.lf 106951319 153689050) (.lf 126172985 181782253))) (.spC (.spT (.lf 107488268 154038549) (.lf 127099292 182338001)) (.spT (.lf 108422393 154418569) (.lf 127908445 182898184)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_43_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108664046 154722378) (.lf 128787017 183397613)) (.spT (.lf 109409780 155156896) (.lf 129670850 184028922))) (.spC (.spT (.lf 110158443 155465868) (.lf 130558155 184535457)) (.spT (.lf 110914433 155906362) (.lf 131454142 185175448)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_43 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 100932123 151577638) (.lf 118525796 178431138)) (.spT (.lf 101624794 151625752) (.lf 119339208 178663542))) (.spC (.spT (.lf 102322525 151674235) (.lf 120158562 178897659)) (.spT (.lf 103024051 151722965) (.lf 120982372 179133033)))) (.spC (.spC (.spT (.lf 103730241 151890286) (.lf 121811659 179488240)) (.spT (.lf 104442115 152059158) (.lf 122647622 179846510))) (.spC (.spT (.lf 104727124 152335087) (.lf 123549049 180326668)) (.spT (.lf 105445487 152627351) (.lf 124396520 180810937))))) (.spC (.spC (.spC (.spT (.lf 106222342 153389108) (.lf 125312994 181290830)) (.spT (.lf 106951319 153689050) (.lf 126172985 181782253))) (.spC (.spT (.lf 107488268 154038549) (.lf 127099292 182338001)) (.spT (.lf 108422393 154418569) (.lf 127908445 182898184)))) (.spC (.spC (.spT (.lf 108664046 154722378) (.lf 128787017 183397613)) (.spT (.lf 109409780 155156896) (.lf 129670850 184028922))) (.spC (.spT (.lf 110158443 155465868) (.lf 130558155 184535457)) (.spT (.lf 110914433 155906362) (.lf 131454142 185175448)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B6_sub_43_p0 c4_B6_sub_43_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B6_sub_43_p2 c4_B6_sub_43_p3))

private theorem c4_B6_sub_44_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 189303258 286915148) (.lf 223841266 341126705)) (.spT (.lf 192591237 288494896) (.lf 228256281 343775714))) (.spC (.spT (.lf 196000174 291117586) (.lf 232296503 346469487)) (.spT (.lf 198555951 293113169) (.lf 236420109 349447648)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_44_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 202849201 294956667) (.lf 240413868 352242784)) (.spT (.lf 205769252 297316949) (.lf 244440504 355085115))) (.spC (.spT (.lf 208525169 299779493) (.lf 248290434 357972563)) (.spT (.lf 211809030 301795631) (.lf 252200520 360905127)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_44 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 189303258 286915148) (.lf 223841266 341126705)) (.spT (.lf 192591237 288494896) (.lf 228256281 343775714))) (.spC (.spT (.lf 196000174 291117586) (.lf 232296503 346469487)) (.spT (.lf 198555951 293113169) (.lf 236420109 349447648)))) (.spC (.spC (.spT (.lf 202849201 294956667) (.lf 240413868 352242784)) (.spT (.lf 205769252 297316949) (.lf 244440504 355085115))) (.spC (.spT (.lf 208525169 299779493) (.lf 248290434 357972563)) (.spT (.lf 211809030 301795631) (.lf 252200520 360905127))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B6_sub_44_p0 c4_B6_sub_44_p1)

private theorem c4_B6_sub_45_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 364471608 563647560) (.lf 364471608 563647560)) (.lf 433975496 675531867)) (.spT (.lf 379021373 573937289) (.lf 451299867 688525145))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_45_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 393897466 585491519) (.lf 467924600 701558754)) (.spT (.lf 406642363 594949226) (.lf 484188116 714104895))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_45 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 364471608 563647560) (.lf 364471608 563647560)) (.lf 433975496 675531867)) (.spT (.lf 379021373 573937289) (.lf 451299867 688525145))) (.spC (.spT (.lf 393897466 585491519) (.lf 467924600 701558754)) (.spT (.lf 406642363 594949226) (.lf 484188116 714104895)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B6_sub_45_p0 c4_B6_sub_45_p1)

theorem c4_B6_sub_46 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 711484105 1139298045) (.lf 711484105 1139298045)) (.lf 843240420 1369871597)) (.spT (.spC (.lf 768422610 1182219068) (.lf 768422610 1182219068)) (.lf 906526212 1419473975))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39097861 58208050) (.lf 39097861 58208050)) (.spC (.lf 38869441 57560860) (.lf 38869441 57560860))) (.spC (.spC (.lf 38718160 56993030) (.lf 38718160 56993030)) (.spC (.lf 38567212 56502449) (.lf 38567212 56502449)))) (.spC (.spC (.spC (.lf 38474608 56093067) (.lf 38474608 56093067)) (.spC (.lf 38399535 55717705) (.lf 38399535 55717705))) (.spC (.spC (.lf 38361999 55398638) (.lf 38361999 55398638)) (.spC (.lf 38343277 55136526) (.lf 38343277 55136526))))) (.spC (.spC (.spC (.spC (.lf 38343277 54897880) (.lf 38343277 54897880)) (.spC (.spC (.lf 38361981 54748139) (.lf 38361981 54748139)) (.spC (.lf 38380722 54654436) (.lf 38380722 54654436)))) (.spC (.spC (.spC (.lf 38399554 54579171) (.lf 38399554 54579171)) (.spC (.lf 38418304 54485422) (.lf 38418304 54485422))) (.spC (.spC (.lf 38418276 54410404) (.spT (.lf 33482261 47334846) (.lf 38437035 54391646))) (.spC (.spT (.lf 33498634 47237491) (.lf 38455831 54372850)) (.spT (.lf 33439845 47196452) (.lf 38474608 54335295)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33439510 47158747) (.lf 38474223 54297519)) (.spT (.lf 33455846 47136464) (.lf 38493019 54278724))) (.spC (.spT (.lf 33472166 47095408) (.lf 38511796 54241151)) (.spT (.lf 33488518 47073103) (.lf 38530609 54222338)))) (.spC (.spC (.spT (.lf 33504886 47031982) (.lf 38549442 54184710)) (.spT (.lf 33445917 47009666) (.lf 38568265 54165887))) (.spC (.spT (.lf 33462256 46987338) (.lf 38587106 54147055)) (.spT (.lf 33478595 46927299) (.lf 38605947 54128213))))) (.spC (.spC (.spC (.spT (.lf 33495078 46867045) (.lf 38624955 54109224)) (.spT (.lf 33511433 46901266) (.lf 38643814 54071505))) (.spC (.spT (.lf 33527804 46803372) (.lf 38662693 54052627)) (.spT (.lf 33544175 46780954) (.lf 38681571 54033748)))) (.spC (.spC (.spT (.lf 33560562 46758514) (.lf 38700468 54014852)) (.spT (.lf 33576957 46754969) (.lf 38719374 54014852))) (.spC (.spT (.lf 33593336 46732540) (.lf 38738261 53995964)) (.spT (.lf 33474689 46706519) (.lf 38776110 53977040)))))))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 65665458 98152461) (.spT (.lf 56743117 84672886) (.lf 65729584 98024208))) (.spC (.spT (.lf 56770851 84505888) (.lf 65761710 97863735)) (.spT (.lf 56826318 84300081) (.lf 65825962 97670980)))) (.spC (.spC (.spT (.lf 56909466 84151950) (.lf 65922277 97542413)) (.spT (.lf 56965096 83881100) (.lf 65986717 97413533))) (.spC (.spT (.lf 56919390 83732228) (.lf 66083283 97284463)) (.spT (.lf 56901402 83511769) (.lf 66212541 97219834))))) (.spC (.spC (.spC (.spT (.lf 56984450 83394085) (.lf 66309178 97122157)) (.spT (.lf 57095857 83302428) (.lf 66438815 97057339))) (.spC (.spT (.lf 57179602 83217244) (.lf 66536265 96992330)) (.spT (.lf 57319338 83151060) (.lf 66698866 96959810)))) (.spC (.spC (.spT (.lf 57402879 83098064) (.lf 66796078 96926939)) (.spT (.lf 57543229 83064253) (.lf 66959394 96926939))) (.spC (.spT (.lf 57655728 83004423) (.lf 67090302 96894212)) (.spT (.lf 57505863 82977268) (.lf 67221466 96894212)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57642439 82937557) (.lf 67381116 96887554)) (.spT (.lf 57755077 82943215) (.lf 67512784 96920471))) (.spC (.spT (.lf 57896426 82909039) (.lf 67678014 96920503)) (.spT (.lf 58037913 82907876) (.lf 67843405 96953581)))) (.spC (.spC (.spT (.lf 58179568 82906641) (.lf 68008993 96986628)) (.spT (.lf 58293311 82912354) (.lf 68141953 97019868))) (.spC (.spT (.lf 58435629 82911119) (.lf 68308316 97053075)) (.spT (.lf 58578504 82943347) (.lf 68475329 97119880))))) (.spC (.spC (.spC (.spT (.lf 58721829 82940310) (.lf 68642868 97151529)) (.spT (.lf 58865403 82972696) (.lf 68810699 97218661))) (.spC (.spT (.lf 59009117 83005245) (.lf 68978694 97285991)) (.spT (.lf 58883287 82767683) (.lf 69147346 97353451)))) (.spC (.spC (.spT (.lf 59026881 82799379) (.lf 69315971 97420716)) (.spT (.lf 59171201 83102848) (.lf 69485447 97488507))) (.spC (.spT (.lf 59344951 83128729) (.lf 69689483 97556629)) (.spT (.lf 59489977 83195654) (.lf 69859790 97658813))))))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 100932123 151577638) (.lf 118525796 178431138)) (.spT (.lf 101624794 151625752) (.lf 119339208 178663542))) (.spC (.spT (.lf 102322525 151674235) (.lf 120158562 178897659)) (.spT (.lf 103024051 151722965) (.lf 120982372 179133033)))) (.spC (.spC (.spT (.lf 103730241 151890286) (.lf 121811659 179488240)) (.spT (.lf 104442115 152059158) (.lf 122647622 179846510))) (.spC (.spT (.lf 104727124 152335087) (.lf 123549049 180326668)) (.spT (.lf 105445487 152627351) (.lf 124396520 180810937))))) (.spC (.spC (.spC (.spT (.lf 106222342 153389108) (.lf 125312994 181290830)) (.spT (.lf 106951319 153689050) (.lf 126172985 181782253))) (.spC (.spT (.lf 107488268 154038549) (.lf 127099292 182338001)) (.spT (.lf 108422393 154418569) (.lf 127908445 182898184)))) (.spC (.spC (.spT (.lf 108664046 154722378) (.lf 128787017 183397613)) (.spT (.lf 109409780 155156896) (.lf 129670850 184028922))) (.spC (.spT (.lf 110158443 155465868) (.lf 130558155 184535457)) (.spT (.lf 110914433 155906362) (.lf 131454142 185175448)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 189303258 286915148) (.lf 223841266 341126705)) (.spT (.lf 192591237 288494896) (.lf 228256281 343775714))) (.spC (.spT (.lf 196000174 291117586) (.lf 232296503 346469487)) (.spT (.lf 198555951 293113169) (.lf 236420109 349447648)))) (.spC (.spC (.spT (.lf 202849201 294956667) (.lf 240413868 352242784)) (.spT (.lf 205769252 297316949) (.lf 244440504 355085115))) (.spC (.spT (.lf 208525169 299779493) (.lf 248290434 357972563)) (.spT (.lf 211809030 301795631) (.lf 252200520 360905127))))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 364471608 563647560) (.lf 364471608 563647560)) (.lf 433975496 675531867)) (.spT (.lf 379021373 573937289) (.lf 451299867 688525145))) (.spC (.spT (.lf 393897466 585491519) (.lf 467924600 701558754)) (.spT (.lf 406642363 594949226) (.lf 484188116 714104895)))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 711484105 1139298045) (.lf 711484105 1139298045)) (.lf 843240420 1369871597)) (.spT (.spC (.lf 768422610 1182219068) (.lf 768422610 1182219068)) (.lf 906526212 1419473975))) = true) :=
  ⟨c4_B6_sub_41, c4_B6_sub_42, c4_B6_sub_43, c4_B6_sub_44, c4_B6_sub_45, c4_B6_sub_46⟩
