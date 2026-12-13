-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:33.34479+00:00
-- url     : https://prove2.me/submissions/527f829a-44f7-4e54-baf5-838548b42382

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_53_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38127350 38127350) (.lf 40144973 46712810)) (.spT (.lf 38094901 38094901) (.lf 40144973 46693208))) (.spC (.spT (.lf 38063917 38063917) (.lf 40125371 46653994)) (.spT (.lf 38034351 38034351) (.lf 40125371 46634402)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38006161 38006161) (.lf 40105808 46595274)) (.spT (.lf 37979303 37979303) (.lf 40105808 46575691))) (.spC (.spT (.lf 37953739 37953739) (.lf 40105808 46536525)) (.spT (.lf 37929429 37929429) (.lf 40086225 46516942)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37906335 37906335) (.lf 40086225 46497321)) (.spT (.lf 37884423 37884423) (.lf 40086225 46477748))) (.spC (.spT (.lf 37863657 37863657) (.lf 40086225 46458175)) (.spT (.lf 37844004 37844004) (.lf 40086225 46438601)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37825433 37825433) (.lf 40086225 46419028)) (.spT (.lf 37807913 37807913) (.lf 40086225 46399454))) (.spC (.spT (.lf 37791414 37791414) (.lf 40086215 46379881)) (.spT (.lf 37775908 37775908) (.lf 40086215 46360298)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37761367 37761367) (.lf 40105741 46360537)) (.spT (.lf 37747764 37747764) (.lf 40105741 46340954))) (.spC (.spT (.lf 37735075 37735075) (.lf 40105741 46321371)) (.spT (.lf 37723274 37723274) (.lf 40125324 46321371)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37712339 37712339) (.lf 40125324 46301769)) (.spT (.lf 37702245 37702245) (.lf 40125324 46301769))) (.spC (.spT (.lf 37692970 37692970) (.lf 40144926 46301769)) (.spT (.lf 37684494 37684494) (.lf 40144926 46282167)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37676796 37676796) (.lf 40164518 46282167)) (.spT (.lf 37669855 37669855) (.lf 40164518 46262556))) (.spC (.spT (.lf 37663652 37663652) (.lf 40184130 46262556)) (.spT (.lf 37658169 37658169) (.lf 40184130 46262556)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_53_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37653388 37653388) (.lf 40203741 46262556)) (.spT (.lf 37649291 37649291) (.lf 40223372 46262556))) (.spC (.spT (.lf 37645861 37645861) (.lf 40223372 46262556)) (.spT (.lf 37643082 37643082) (.lf 40243022 46262556)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_53 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38127350 38127350) (.lf 40144973 46712810)) (.spT (.lf 38094901 38094901) (.lf 40144973 46693208))) (.spC (.spT (.lf 38063917 38063917) (.lf 40125371 46653994)) (.spT (.lf 38034351 38034351) (.lf 40125371 46634402)))) (.spC (.spC (.spT (.lf 38006161 38006161) (.lf 40105808 46595274)) (.spT (.lf 37979303 37979303) (.lf 40105808 46575691))) (.spC (.spT (.lf 37953739 37953739) (.lf 40105808 46536525)) (.spT (.lf 37929429 37929429) (.lf 40086225 46516942))))) (.spC (.spC (.spC (.spT (.lf 37906335 37906335) (.lf 40086225 46497321)) (.spT (.lf 37884423 37884423) (.lf 40086225 46477748))) (.spC (.spT (.lf 37863657 37863657) (.lf 40086225 46458175)) (.spT (.lf 37844004 37844004) (.lf 40086225 46438601)))) (.spC (.spC (.spT (.lf 37825433 37825433) (.lf 40086225 46419028)) (.spT (.lf 37807913 37807913) (.lf 40086225 46399454))) (.spC (.spT (.lf 37791414 37791414) (.lf 40086215 46379881)) (.spT (.lf 37775908 37775908) (.lf 40086215 46360298)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37761367 37761367) (.lf 40105741 46360537)) (.spT (.lf 37747764 37747764) (.lf 40105741 46340954))) (.spC (.spT (.lf 37735075 37735075) (.lf 40105741 46321371)) (.spT (.lf 37723274 37723274) (.lf 40125324 46321371)))) (.spC (.spC (.spT (.lf 37712339 37712339) (.lf 40125324 46301769)) (.spT (.lf 37702245 37702245) (.lf 40125324 46301769))) (.spC (.spT (.lf 37692970 37692970) (.lf 40144926 46301769)) (.spT (.lf 37684494 37684494) (.lf 40144926 46282167))))) (.spC (.spC (.spC (.spT (.lf 37676796 37676796) (.lf 40164518 46282167)) (.spT (.lf 37669855 37669855) (.lf 40164518 46262556))) (.spC (.spT (.lf 37663652 37663652) (.lf 40184130 46262556)) (.spT (.lf 37658169 37658169) (.lf 40184130 46262556)))) (.spC (.spC (.spT (.lf 37653388 37653388) (.lf 40203741 46262556)) (.spT (.lf 37649291 37649291) (.lf 40223372 46262556))) (.spC (.spT (.lf 37645861 37645861) (.lf 40223372 46262556)) (.spT (.lf 37643082 37643082) (.lf 40243022 46262556))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B2b_sub_53_p0 c4_B2b_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B2b_sub_53_p2 c4_B2b_sub_53_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B2b_sub_53_p4 c4_B2b_sub_53_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B2b_sub_53_p6 c4_B2b_sub_53_p7)))

private theorem c4_B2b_sub_54_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66040147 66040147) (.lf 69407338 82669669)) (.spT (.lf 65934831 65934831) (.lf 69407338 82534108))) (.spC (.spT (.lf 65846363 65846363) (.lf 69441228 82466344)) (.spT (.lf 65773222 65773222) (.lf 69441228 82364623)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65714061 65714061) (.lf 69475118 82330782)) (.spT (.lf 65667680 65667680) (.lf 69509058 82262902))) (.spC (.spT (.lf 65633008 65633008) (.lf 69576888 82228962)) (.spT (.lf 65609086 65609086) (.lf 69644868 82228962)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65595052 65595052) (.lf 69677599 82194625)) (.spT (.lf 65590130 65590130) (.lf 69779716 82228664))) (.spC (.spT (.lf 65593622 65593622) (.lf 69847877 82228697)) (.spT (.lf 65604894 65604894) (.lf 69916121 82228697)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65623372 65623372) (.lf 70018588 82262819)) (.spT (.lf 65648535 65648535) (.lf 70121254 82297042))) (.spC (.spT (.lf 65679909 65679909) (.lf 70224088 82331280)) (.spT (.lf 65717061 65717061) (.lf 70327006 82399892)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65759596 65759596) (.lf 70462145 82464888)) (.spT (.lf 65807151 65807151) (.lf 70565411 82499310))) (.spC (.spT (.lf 65859395 65859395) (.lf 70668796 82568239)) (.spT (.lf 65916024 65916024) (.lf 70806955 82637319)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65976756 65976756) (.lf 70910679 82706552)) (.spT (.lf 66041334 66041334) (.lf 71049312 82775868))) (.spC (.spT (.lf 66109520 66109520) (.lf 71188419 82880148)) (.spT (.lf 66181094 66181094) (.lf 71327527 82949702)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66255852 66255852) (.lf 71466548 83053294)) (.spT (.lf 60977212 70850757) (.lf 71606268 83158084))) (.spC (.spT (.lf 61066651 70902735) (.lf 71711297 83228114)) (.spT (.lf 61186038 70983787) (.lf 71851495 83333263)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_54_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61335493 71058823) (.lf 72027001 83438464)) (.spT (.lf 61455406 71140232) (.lf 72167816 83544076))) (.spC (.spT (.lf 61575524 71221737) (.lf 72308873 83649825)) (.spT (.lf 61695848 71303425) (.lf 72450170 83755798)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_54 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66040147 66040147) (.lf 69407338 82669669)) (.spT (.lf 65934831 65934831) (.lf 69407338 82534108))) (.spC (.spT (.lf 65846363 65846363) (.lf 69441228 82466344)) (.spT (.lf 65773222 65773222) (.lf 69441228 82364623)))) (.spC (.spC (.spT (.lf 65714061 65714061) (.lf 69475118 82330782)) (.spT (.lf 65667680 65667680) (.lf 69509058 82262902))) (.spC (.spT (.lf 65633008 65633008) (.lf 69576888 82228962)) (.spT (.lf 65609086 65609086) (.lf 69644868 82228962))))) (.spC (.spC (.spC (.spT (.lf 65595052 65595052) (.lf 69677599 82194625)) (.spT (.lf 65590130 65590130) (.lf 69779716 82228664))) (.spC (.spT (.lf 65593622 65593622) (.lf 69847877 82228697)) (.spT (.lf 65604894 65604894) (.lf 69916121 82228697)))) (.spC (.spC (.spT (.lf 65623372 65623372) (.lf 70018588 82262819)) (.spT (.lf 65648535 65648535) (.lf 70121254 82297042))) (.spC (.spT (.lf 65679909 65679909) (.lf 70224088 82331280)) (.spT (.lf 65717061 65717061) (.lf 70327006 82399892)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65759596 65759596) (.lf 70462145 82464888)) (.spT (.lf 65807151 65807151) (.lf 70565411 82499310))) (.spC (.spT (.lf 65859395 65859395) (.lf 70668796 82568239)) (.spT (.lf 65916024 65916024) (.lf 70806955 82637319)))) (.spC (.spC (.spT (.lf 65976756 65976756) (.lf 70910679 82706552)) (.spT (.lf 66041334 66041334) (.lf 71049312 82775868))) (.spC (.spT (.lf 66109520 66109520) (.lf 71188419 82880148)) (.spT (.lf 66181094 66181094) (.lf 71327527 82949702))))) (.spC (.spC (.spC (.spT (.lf 66255852 66255852) (.lf 71466548 83053294)) (.spT (.lf 60977212 70850757) (.lf 71606268 83158084))) (.spC (.spT (.lf 61066651 70902735) (.lf 71711297 83228114)) (.spT (.lf 61186038 70983787) (.lf 71851495 83333263)))) (.spC (.spC (.spT (.lf 61335493 71058823) (.lf 72027001 83438464)) (.spT (.lf 61455406 71140232) (.lf 72167816 83544076))) (.spC (.spT (.lf 61575524 71221737) (.lf 72308873 83649825)) (.spT (.lf 61695848 71303425) (.lf 72450170 83755798))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B2b_sub_54_p0 c4_B2b_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B2b_sub_54_p2 c4_B2b_sub_54_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B2b_sub_54_p4 c4_B2b_sub_54_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B2b_sub_54_p6 c4_B2b_sub_54_p7)))

private theorem c4_B2b_sub_55_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106408750 127534138) (.lf 124957064 150475474)) (.spT (.lf 107034070 127888868) (.lf 125691386 150965021))) (.spC (.spT (.lf 107558550 128144637) (.lf 126307288 151333865)) (.spT (.lf 107694340 128503201) (.lf 127049544 151828703)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_55_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108717421 128885730) (.lf 127668164 152324807)) (.spT (.lf 108854674 129373200) (.lf 128418418 152950018))) (.spC (.spT (.lf 109494380 129738500) (.lf 129173093 153453873)) (.spT (.lf 110137833 129977942) (.lf 129932191 154086454)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_55_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 110785882 130474687) (.lf 130696709 154725053)) (.spT (.lf 111436926 131100979) (.lf 131464760 155237087))) (.spC (.spT (.lf 112091806 131602199) (.lf 132237338 155880148)) (.spT (.lf 112750524 132171873) (.lf 133014443 156592494)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_55_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 113413215 132612786) (.lf 133796236 157176939)) (.spT (.lf 113553986 133123654) (.lf 134582502 157832160))) (.spC (.spT (.lf 114221308 133638306) (.lf 135373402 158492016)) (.spT (.lf 114892540 134155196) (.lf 136168936 159154961)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_55 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 106408750 127534138) (.lf 124957064 150475474)) (.spT (.lf 107034070 127888868) (.lf 125691386 150965021))) (.spC (.spT (.lf 107558550 128144637) (.lf 126307288 151333865)) (.spT (.lf 107694340 128503201) (.lf 127049544 151828703)))) (.spC (.spC (.spT (.lf 108717421 128885730) (.lf 127668164 152324807)) (.spT (.lf 108854674 129373200) (.lf 128418418 152950018))) (.spC (.spT (.lf 109494380 129738500) (.lf 129173093 153453873)) (.spT (.lf 110137833 129977942) (.lf 129932191 154086454))))) (.spC (.spC (.spC (.spT (.lf 110785882 130474687) (.lf 130696709 154725053)) (.spT (.lf 111436926 131100979) (.lf 131464760 155237087))) (.spC (.spT (.lf 112091806 131602199) (.lf 132237338 155880148)) (.spT (.lf 112750524 132171873) (.lf 133014443 156592494)))) (.spC (.spC (.spT (.lf 113413215 132612786) (.lf 133796236 157176939)) (.spT (.lf 113553986 133123654) (.lf 134582502 157832160))) (.spC (.spT (.lf 114221308 133638306) (.lf 135373402 158492016)) (.spT (.lf 114892540 134155196) (.lf 136168936 159154961)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B2b_sub_55_p0 c4_B2b_sub_55_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B2b_sub_55_p2 c4_B2b_sub_55_p3))

private theorem c4_B2b_sub_56_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 199419438 242766832) (.lf 199419438 242766832)) (.lf 235259797 289634994)) (.spT (.spC (.lf 201626445 245154742) (.lf 201626445 245154742)) (.lf 238964676 292760986))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_56_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 204605131 247511044) (.lf 204605131 247511044)) (.lf 242494970 295820589)) (.spT (.spC (.lf 207827259 250091730) (.lf 207827259 250091730)) (.lf 246313788 299162055))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_56_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 210898558 252521753) (.lf 210898558 252521753)) (.lf 249953846 302317246)) (.spT (.spC (.lf 213801783 255031353) (.lf 213801783 255031353)) (.lf 253394706 305512329))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_56_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 216746729 258337743) (.lf 216746729 258337743)) (.lf 256885012 308510597)) (.spT (.spC (.lf 219733397 260933300) (.lf 219733397 260933300)) (.lf 260424766 311797512))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_56 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 199419438 242766832) (.lf 199419438 242766832)) (.lf 235259797 289634994)) (.spT (.spC (.lf 201626445 245154742) (.lf 201626445 245154742)) (.lf 238964676 292760986))) (.spC (.spT (.spC (.lf 204605131 247511044) (.lf 204605131 247511044)) (.lf 242494970 295820589)) (.spT (.spC (.lf 207827259 250091730) (.lf 207827259 250091730)) (.lf 246313788 299162055)))) (.spC (.spC (.spT (.spC (.lf 210898558 252521753) (.lf 210898558 252521753)) (.lf 249953846 302317246)) (.spT (.spC (.lf 213801783 255031353) (.lf 213801783 255031353)) (.lf 253394706 305512329))) (.spC (.spT (.spC (.lf 216746729 258337743) (.lf 216746729 258337743)) (.lf 256885012 308510597)) (.spT (.spC (.lf 219733397 260933300) (.lf 219733397 260933300)) (.lf 260424766 311797512))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B2b_sub_56_p0 c4_B2b_sub_56_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B2b_sub_56_p2 c4_B2b_sub_56_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38127350 38127350) (.lf 40144973 46712810)) (.spT (.lf 38094901 38094901) (.lf 40144973 46693208))) (.spC (.spT (.lf 38063917 38063917) (.lf 40125371 46653994)) (.spT (.lf 38034351 38034351) (.lf 40125371 46634402)))) (.spC (.spC (.spT (.lf 38006161 38006161) (.lf 40105808 46595274)) (.spT (.lf 37979303 37979303) (.lf 40105808 46575691))) (.spC (.spT (.lf 37953739 37953739) (.lf 40105808 46536525)) (.spT (.lf 37929429 37929429) (.lf 40086225 46516942))))) (.spC (.spC (.spC (.spT (.lf 37906335 37906335) (.lf 40086225 46497321)) (.spT (.lf 37884423 37884423) (.lf 40086225 46477748))) (.spC (.spT (.lf 37863657 37863657) (.lf 40086225 46458175)) (.spT (.lf 37844004 37844004) (.lf 40086225 46438601)))) (.spC (.spC (.spT (.lf 37825433 37825433) (.lf 40086225 46419028)) (.spT (.lf 37807913 37807913) (.lf 40086225 46399454))) (.spC (.spT (.lf 37791414 37791414) (.lf 40086215 46379881)) (.spT (.lf 37775908 37775908) (.lf 40086215 46360298)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37761367 37761367) (.lf 40105741 46360537)) (.spT (.lf 37747764 37747764) (.lf 40105741 46340954))) (.spC (.spT (.lf 37735075 37735075) (.lf 40105741 46321371)) (.spT (.lf 37723274 37723274) (.lf 40125324 46321371)))) (.spC (.spC (.spT (.lf 37712339 37712339) (.lf 40125324 46301769)) (.spT (.lf 37702245 37702245) (.lf 40125324 46301769))) (.spC (.spT (.lf 37692970 37692970) (.lf 40144926 46301769)) (.spT (.lf 37684494 37684494) (.lf 40144926 46282167))))) (.spC (.spC (.spC (.spT (.lf 37676796 37676796) (.lf 40164518 46282167)) (.spT (.lf 37669855 37669855) (.lf 40164518 46262556))) (.spC (.spT (.lf 37663652 37663652) (.lf 40184130 46262556)) (.spT (.lf 37658169 37658169) (.lf 40184130 46262556)))) (.spC (.spC (.spT (.lf 37653388 37653388) (.lf 40203741 46262556)) (.spT (.lf 37649291 37649291) (.lf 40223372 46262556))) (.spC (.spT (.lf 37645861 37645861) (.lf 40223372 46262556)) (.spT (.lf 37643082 37643082) (.lf 40243022 46262556))))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66040147 66040147) (.lf 69407338 82669669)) (.spT (.lf 65934831 65934831) (.lf 69407338 82534108))) (.spC (.spT (.lf 65846363 65846363) (.lf 69441228 82466344)) (.spT (.lf 65773222 65773222) (.lf 69441228 82364623)))) (.spC (.spC (.spT (.lf 65714061 65714061) (.lf 69475118 82330782)) (.spT (.lf 65667680 65667680) (.lf 69509058 82262902))) (.spC (.spT (.lf 65633008 65633008) (.lf 69576888 82228962)) (.spT (.lf 65609086 65609086) (.lf 69644868 82228962))))) (.spC (.spC (.spC (.spT (.lf 65595052 65595052) (.lf 69677599 82194625)) (.spT (.lf 65590130 65590130) (.lf 69779716 82228664))) (.spC (.spT (.lf 65593622 65593622) (.lf 69847877 82228697)) (.spT (.lf 65604894 65604894) (.lf 69916121 82228697)))) (.spC (.spC (.spT (.lf 65623372 65623372) (.lf 70018588 82262819)) (.spT (.lf 65648535 65648535) (.lf 70121254 82297042))) (.spC (.spT (.lf 65679909 65679909) (.lf 70224088 82331280)) (.spT (.lf 65717061 65717061) (.lf 70327006 82399892)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65759596 65759596) (.lf 70462145 82464888)) (.spT (.lf 65807151 65807151) (.lf 70565411 82499310))) (.spC (.spT (.lf 65859395 65859395) (.lf 70668796 82568239)) (.spT (.lf 65916024 65916024) (.lf 70806955 82637319)))) (.spC (.spC (.spT (.lf 65976756 65976756) (.lf 70910679 82706552)) (.spT (.lf 66041334 66041334) (.lf 71049312 82775868))) (.spC (.spT (.lf 66109520 66109520) (.lf 71188419 82880148)) (.spT (.lf 66181094 66181094) (.lf 71327527 82949702))))) (.spC (.spC (.spC (.spT (.lf 66255852 66255852) (.lf 71466548 83053294)) (.spT (.lf 60977212 70850757) (.lf 71606268 83158084))) (.spC (.spT (.lf 61066651 70902735) (.lf 71711297 83228114)) (.spT (.lf 61186038 70983787) (.lf 71851495 83333263)))) (.spC (.spC (.spT (.lf 61335493 71058823) (.lf 72027001 83438464)) (.spT (.lf 61455406 71140232) (.lf 72167816 83544076))) (.spC (.spT (.lf 61575524 71221737) (.lf 72308873 83649825)) (.spT (.lf 61695848 71303425) (.lf 72450170 83755798))))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 106408750 127534138) (.lf 124957064 150475474)) (.spT (.lf 107034070 127888868) (.lf 125691386 150965021))) (.spC (.spT (.lf 107558550 128144637) (.lf 126307288 151333865)) (.spT (.lf 107694340 128503201) (.lf 127049544 151828703)))) (.spC (.spC (.spT (.lf 108717421 128885730) (.lf 127668164 152324807)) (.spT (.lf 108854674 129373200) (.lf 128418418 152950018))) (.spC (.spT (.lf 109494380 129738500) (.lf 129173093 153453873)) (.spT (.lf 110137833 129977942) (.lf 129932191 154086454))))) (.spC (.spC (.spC (.spT (.lf 110785882 130474687) (.lf 130696709 154725053)) (.spT (.lf 111436926 131100979) (.lf 131464760 155237087))) (.spC (.spT (.lf 112091806 131602199) (.lf 132237338 155880148)) (.spT (.lf 112750524 132171873) (.lf 133014443 156592494)))) (.spC (.spC (.spT (.lf 113413215 132612786) (.lf 133796236 157176939)) (.spT (.lf 113553986 133123654) (.lf 134582502 157832160))) (.spC (.spT (.lf 114221308 133638306) (.lf 135373402 158492016)) (.spT (.lf 114892540 134155196) (.lf 136168936 159154961)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 199419438 242766832) (.lf 199419438 242766832)) (.lf 235259797 289634994)) (.spT (.spC (.lf 201626445 245154742) (.lf 201626445 245154742)) (.lf 238964676 292760986))) (.spC (.spT (.spC (.lf 204605131 247511044) (.lf 204605131 247511044)) (.lf 242494970 295820589)) (.spT (.spC (.lf 207827259 250091730) (.lf 207827259 250091730)) (.lf 246313788 299162055)))) (.spC (.spC (.spT (.spC (.lf 210898558 252521753) (.lf 210898558 252521753)) (.lf 249953846 302317246)) (.spT (.spC (.lf 213801783 255031353) (.lf 213801783 255031353)) (.lf 253394706 305512329))) (.spC (.spT (.spC (.lf 216746729 258337743) (.lf 216746729 258337743)) (.lf 256885012 308510597)) (.spT (.spC (.lf 219733397 260933300) (.lf 219733397 260933300)) (.lf 260424766 311797512))))) = true) :=
  ⟨c4_B2b_sub_53, c4_B2b_sub_54, c4_B2b_sub_55, c4_B2b_sub_56⟩
