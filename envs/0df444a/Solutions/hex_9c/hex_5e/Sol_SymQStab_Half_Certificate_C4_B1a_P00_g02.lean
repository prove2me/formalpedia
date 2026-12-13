-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:38.535424+00:00
-- url     : https://prove2.me/submissions/f4398004-3540-408c-8311-8e78d025139b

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_7_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 33015757 36320115) (.lf 33015757 36320115)) (.lf 36908444 40645324)) (.lf 36800630 40537509)) (.lf 36621813 40358692)) (.spC (.lf 35842625 39508669) (.lf 35842625 39508669))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35290599 38782405) (.lf 35290599 38782405)) (.spC (.lf 34743458 38166871) (.lf 34743458 38166871))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34280872 37603454) (.lf 34146962 37469544)) (.spC (.lf 33848201 37104218) (.spC (.lf 33749036 37005053) (.lf 33749036 37005053)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33552124 36791303) (.lf 33552124 36791303)) (.spC (.lf 33372264 36562390) (.lf 33372264 36562390))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33193547 36367322) (.lf 33161131 36334906)) (.spC (.lf 33031942 36173396) (.spT (.lf 30401768 30401768) (.lf 32999684 36141139)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30316915 30316915) (.lf 32915601 36046732)) (.spT (.lf 30234158 30234158) (.lf 32851406 35966489))) (.spC (.spT (.lf 30153429 30153429) (.lf 32771289 35870386)) (.spT (.lf 30074662 30074662) (.lf 32707345 35806442)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29997795 29997795) (.lf 32627383 35710493)) (.spT (.lf 29922768 29922768) (.lf 32579612 35646799))) (.spC (.spT (.lf 29849522 29849522) (.lf 32500304 35551599)) (.spT (.lf 29778003 29778003) (.lf 32436858 35472291)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29708157 29708157) (.lf 32374221 35409645)) (.spT (.lf 29639934 29639934) (.lf 32311052 35330683))) (.spC (.spT (.lf 29573284 29573284) (.lf 32263783 35267653)) (.spT (.lf 29508161 29508161) (.lf 32200829 35188960)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29444520 29444520) (.lf 32137913 35126067)) (.spT (.lf 29382317 29382317) (.lf 32090882 35063359))) (.spC (.spT (.lf 29321510 29321510) (.lf 32028312 35000819)) (.spT (.lf 29262059 29262059) (.lf 31981418 34953925)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p9 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29203926 29203926) (.lf 31919275 34876090)) (.spT (.lf 29147073 29147073) (.lf 31872541 34813778))) (.spC (.spT (.lf 29091465 29091465) (.lf 31825898 34767112)) (.spT (.lf 29037066 29037066) (.lf 31779301 34704982)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p10 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28983844 28983844) (.lf 31732802 34642958)) (.spT (.lf 28931767 28931767) (.lf 31686364 34596520))) (.spC (.spT (.lf 28880803 28880803) (.lf 31639963 34534670)) (.spT (.lf 28830922 28830922) (.lf 31593638 34488345)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p11 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28782096 28782096) (.lf 31562796 34442175)) (.spT (.lf 28734297 28734297) (.lf 31516607 34395985))) (.spC (.spT (.lf 28687498 28687498) (.lf 31470493 34334482)) (.spT (.lf 28641674 28641674) (.lf 31439775 34288405)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_7_p12 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28596798 28596798) (.lf 31393810 34242530)) (.spT (.lf 28552847 28552847) (.lf 31363167 34196565))) (.spC (.spT (.lf 28509797 28509797) (.lf 31317277 34150683)) (.spT (.lf 28467625 28467625) (.lf 31286709 34120115)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33015757 36320115) (.lf 33015757 36320115)) (.lf 36908444 40645324)) (.lf 36800630 40537509)) (.lf 36621813 40358692)) (.spC (.lf 35842625 39508669) (.lf 35842625 39508669))) (.spC (.spC (.lf 35290599 38782405) (.lf 35290599 38782405)) (.spC (.lf 34743458 38166871) (.lf 34743458 38166871)))) (.spC (.spC (.spC (.lf 34280872 37603454) (.lf 34146962 37469544)) (.spC (.lf 33848201 37104218) (.spC (.lf 33749036 37005053) (.lf 33749036 37005053)))) (.spC (.spC (.spC (.lf 33552124 36791303) (.lf 33552124 36791303)) (.spC (.lf 33372264 36562390) (.lf 33372264 36562390))) (.spC (.spC (.lf 33193547 36367322) (.lf 33161131 36334906)) (.spC (.lf 33031942 36173396) (.spT (.lf 30401768 30401768) (.lf 32999684 36141139))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 30316915 30316915) (.lf 32915601 36046732)) (.spT (.lf 30234158 30234158) (.lf 32851406 35966489))) (.spC (.spT (.lf 30153429 30153429) (.lf 32771289 35870386)) (.spT (.lf 30074662 30074662) (.lf 32707345 35806442)))) (.spC (.spC (.spT (.lf 29997795 29997795) (.lf 32627383 35710493)) (.spT (.lf 29922768 29922768) (.lf 32579612 35646799))) (.spC (.spT (.lf 29849522 29849522) (.lf 32500304 35551599)) (.spT (.lf 29778003 29778003) (.lf 32436858 35472291))))) (.spC (.spC (.spC (.spT (.lf 29708157 29708157) (.lf 32374221 35409645)) (.spT (.lf 29639934 29639934) (.lf 32311052 35330683))) (.spC (.spT (.lf 29573284 29573284) (.lf 32263783 35267653)) (.spT (.lf 29508161 29508161) (.lf 32200829 35188960)))) (.spC (.spC (.spT (.lf 29444520 29444520) (.lf 32137913 35126067)) (.spT (.lf 29382317 29382317) (.lf 32090882 35063359))) (.spC (.spT (.lf 29321510 29321510) (.lf 32028312 35000819)) (.spT (.lf 29262059 29262059) (.lf 31981418 34953925)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29203926 29203926) (.lf 31919275 34876090)) (.spT (.lf 29147073 29147073) (.lf 31872541 34813778))) (.spC (.spT (.lf 29091465 29091465) (.lf 31825898 34767112)) (.spT (.lf 29037066 29037066) (.lf 31779301 34704982)))) (.spC (.spC (.spT (.lf 28983844 28983844) (.lf 31732802 34642958)) (.spT (.lf 28931767 28931767) (.lf 31686364 34596520))) (.spC (.spT (.lf 28880803 28880803) (.lf 31639963 34534670)) (.spT (.lf 28830922 28830922) (.lf 31593638 34488345))))) (.spC (.spC (.spC (.spT (.lf 28782096 28782096) (.lf 31562796 34442175)) (.spT (.lf 28734297 28734297) (.lf 31516607 34395985))) (.spC (.spT (.lf 28687498 28687498) (.lf 31470493 34334482)) (.spT (.lf 28641674 28641674) (.lf 31439775 34288405)))) (.spC (.spC (.spT (.lf 28596798 28596798) (.lf 31393810 34242530)) (.spT (.lf 28552847 28552847) (.lf 31363167 34196565))) (.spC (.spT (.lf 28509797 28509797) (.lf 31317277 34150683)) (.spT (.lf 28467625 28467625) (.lf 31286709 34120115)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p0 c4_B1a_sub_7_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p3 c4_B1a_sub_7_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p5 c4_B1a_sub_7_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p7 c4_B1a_sub_7_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p9 c4_B1a_sub_7_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B1a_sub_7_p11 c4_B1a_sub_7_p12))))

private theorem c4_B1a_sub_8_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 52350477 58010174) (.lf 52350477 58010174)) (.lf 60097408 66696128)) (.spT (.lf 54706430 54706430) (.lf 59717045 66227988))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 54332429 54332429) (.lf 59396564 65820300)) (.spT (.lf 53984989 53984989) (.lf 59107389 65473290))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53661705 53661705) (.lf 58763711 65071427)) (.spT (.lf 53360450 53360450) (.lf 58534389 64784775))) (.spC (.spT (.lf 53079339 53079339) (.lf 58249963 64471740)) (.spT (.lf 52816689 52816689) (.lf 58022868 64159483)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52570999 52570999) (.lf 57829799 63912088)) (.spT (.lf 52340923 52340923) (.lf 57632524 63686631))) (.spC (.spT (.lf 52125251 52125251) (.lf 57407958 63433910)) (.spT (.lf 51922894 51922894) (.lf 57267938 63237883)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51732866 51732866) (.lf 57073212 62987475)) (.spT (.lf 51554276 51554276) (.lf 56961850 62820432))) (.spC (.spT (.lf 51386313 51386313) (.lf 56795349 62653984)) (.spT (.lf 51228242 51228242) (.lf 56684528 62487754)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p5 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51079390 51079390) (.lf 56533270 62311209)) (.spT (.lf 50939143 50939143) (.lf 56422961 62200900))) (.spC (.spT (.lf 50806941 50806941) (.lf 56312867 62063176)) (.spT (.lf 50682268 50682268) (.lf 56202989 61898358)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p6 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50564651 50564651) (.lf 56120953 61789040)) (.spT (.lf 50453654 50453654) (.lf 56038825 61679535))) (.spC (.spT (.lf 50348877 50348877) (.lf 55929521 61542908)) (.spT (.lf 50249948 50249948) (.lf 55874902 61460980)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p7 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50156526 50156526) (.lf 55793795 61352828)) (.spT (.lf 50068293 50068293) (.lf 55712106 61271139))) (.spC (.spT (.lf 49984955 49984955) (.lf 55657712 61189503)) (.spT (.lf 49906240 49906240) (.lf 55603386 61108013)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_8_p8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49831894 49831894) (.lf 55549152 61026576)) (.spT (.lf 49761680 49761680) (.lf 55494957 60945284))) (.spC (.spT (.lf 49695379 49695379) (.lf 55440763 60891063)) (.spT (.lf 49632786 49632786) (.lf 55386622 60809851)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_8 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 52350477 58010174) (.lf 52350477 58010174)) (.lf 60097408 66696128)) (.spT (.lf 54706430 54706430) (.lf 59717045 66227988))) (.spC (.spT (.lf 54332429 54332429) (.lf 59396564 65820300)) (.spT (.lf 53984989 53984989) (.lf 59107389 65473290)))) (.spC (.spC (.spT (.lf 53661705 53661705) (.lf 58763711 65071427)) (.spT (.lf 53360450 53360450) (.lf 58534389 64784775))) (.spC (.spT (.lf 53079339 53079339) (.lf 58249963 64471740)) (.spT (.lf 52816689 52816689) (.lf 58022868 64159483))))) (.spC (.spC (.spC (.spT (.lf 52570999 52570999) (.lf 57829799 63912088)) (.spT (.lf 52340923 52340923) (.lf 57632524 63686631))) (.spC (.spT (.lf 52125251 52125251) (.lf 57407958 63433910)) (.spT (.lf 51922894 51922894) (.lf 57267938 63237883)))) (.spC (.spC (.spT (.lf 51732866 51732866) (.lf 57073212 62987475)) (.spT (.lf 51554276 51554276) (.lf 56961850 62820432))) (.spC (.spT (.lf 51386313 51386313) (.lf 56795349 62653984)) (.spT (.lf 51228242 51228242) (.lf 56684528 62487754)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51079390 51079390) (.lf 56533270 62311209)) (.spT (.lf 50939143 50939143) (.lf 56422961 62200900))) (.spC (.spT (.lf 50806941 50806941) (.lf 56312867 62063176)) (.spT (.lf 50682268 50682268) (.lf 56202989 61898358)))) (.spC (.spC (.spT (.lf 50564651 50564651) (.lf 56120953 61789040)) (.spT (.lf 50453654 50453654) (.lf 56038825 61679535))) (.spC (.spT (.lf 50348877 50348877) (.lf 55929521 61542908)) (.spT (.lf 50249948 50249948) (.lf 55874902 61460980))))) (.spC (.spC (.spC (.spT (.lf 50156526 50156526) (.lf 55793795 61352828)) (.spT (.lf 50068293 50068293) (.lf 55712106 61271139))) (.spC (.spT (.lf 49984955 49984955) (.lf 55657712 61189503)) (.spT (.lf 49906240 49906240) (.lf 55603386 61108013)))) (.spC (.spC (.spT (.lf 49831894 49831894) (.lf 55549152 61026576)) (.spT (.lf 49761680 49761680) (.lf 55494957 60945284))) (.spC (.spT (.lf 49695379 49695379) (.lf 55440763 60891063)) (.spT (.lf 49632786 49632786) (.lf 55386622 60809851))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B1a_sub_8_p0 c4_B1a_sub_8_p1) c4_B1a_sub_8_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B1a_sub_8_p3 c4_B1a_sub_8_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B1a_sub_8_p5 c4_B1a_sub_8_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B1a_sub_8_p7 c4_B1a_sub_8_p8)))

private theorem c4_B1a_sub_9_p0 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 90719356 101476967) (.lf 90719356 101476967)) (.spC (.lf 120959141 137101919) (.lf 120959141 137101919))) (.spT (.lf 95308170 95308170) (.lf 105375517 118463778))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_9_p1 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 94707162 94707162) (.lf 104965691 117848938)) (.spT (.lf 94200714 94200714) (.lf 104556866 117235701))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_9_p2 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93773254 93773254) (.lf 104151505 116729816)) (.spT (.lf 93412358 93412358) (.lf 103897476 116323371))) (.spC (.spT (.lf 93107995 93107995) (.lf 103644438 116019626)) (.spT (.lf 92851984 92851984) (.lf 103492763 115716276)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_9_p3 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92637592 92637592) (.lf 103345338 115470758)) (.spT (.lf 92459230 92459230) (.lf 103294901 115319447))) (.spC (.spT (.lf 92312221 92312221) (.lf 103194027 115168185)) (.spT (.lf 92192627 92192627) (.lf 103143664 115017096)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_9_p4 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92097107 92097107) (.lf 103093399 114916418)) (.spT (.lf 92022814 92022814) (.lf 103093399 114866080))) (.spC (.spT (.lf 91967305 91967305) (.lf 103143738 114815766)) (.spT (.lf 91928474 91928474) (.lf 103143738 114765403)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_9 :
    evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 90719356 101476967) (.lf 90719356 101476967)) (.spC (.lf 120959141 137101919) (.lf 120959141 137101919))) (.spT (.lf 95308170 95308170) (.lf 105375517 118463778))) (.spC (.spT (.lf 94707162 94707162) (.lf 104965691 117848938)) (.spT (.lf 94200714 94200714) (.lf 104556866 117235701)))) (.spC (.spC (.spT (.lf 93773254 93773254) (.lf 104151505 116729816)) (.spT (.lf 93412358 93412358) (.lf 103897476 116323371))) (.spC (.spT (.lf 93107995 93107995) (.lf 103644438 116019626)) (.spT (.lf 92851984 92851984) (.lf 103492763 115716276))))) (.spC (.spC (.spC (.spT (.lf 92637592 92637592) (.lf 103345338 115470758)) (.spT (.lf 92459230 92459230) (.lf 103294901 115319447))) (.spC (.spT (.lf 92312221 92312221) (.lf 103194027 115168185)) (.spT (.lf 92192627 92192627) (.lf 103143664 115017096)))) (.spC (.spC (.spT (.lf 92097107 92097107) (.lf 103093399 114916418)) (.spT (.lf 92022814 92022814) (.lf 103093399 114866080))) (.spC (.spT (.lf 91967305 91967305) (.lf 103143738 114815766)) (.spT (.lf 91928474 91928474) (.lf 103143738 114765403)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B1a_sub_9_p0 c4_B1a_sub_9_p1) c4_B1a_sub_9_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B1a_sub_9_p3 c4_B1a_sub_9_p4))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33015757 36320115) (.lf 33015757 36320115)) (.lf 36908444 40645324)) (.lf 36800630 40537509)) (.lf 36621813 40358692)) (.spC (.lf 35842625 39508669) (.lf 35842625 39508669))) (.spC (.spC (.lf 35290599 38782405) (.lf 35290599 38782405)) (.spC (.lf 34743458 38166871) (.lf 34743458 38166871)))) (.spC (.spC (.spC (.lf 34280872 37603454) (.lf 34146962 37469544)) (.spC (.lf 33848201 37104218) (.spC (.lf 33749036 37005053) (.lf 33749036 37005053)))) (.spC (.spC (.spC (.lf 33552124 36791303) (.lf 33552124 36791303)) (.spC (.lf 33372264 36562390) (.lf 33372264 36562390))) (.spC (.spC (.lf 33193547 36367322) (.lf 33161131 36334906)) (.spC (.lf 33031942 36173396) (.spT (.lf 30401768 30401768) (.lf 32999684 36141139))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 30316915 30316915) (.lf 32915601 36046732)) (.spT (.lf 30234158 30234158) (.lf 32851406 35966489))) (.spC (.spT (.lf 30153429 30153429) (.lf 32771289 35870386)) (.spT (.lf 30074662 30074662) (.lf 32707345 35806442)))) (.spC (.spC (.spT (.lf 29997795 29997795) (.lf 32627383 35710493)) (.spT (.lf 29922768 29922768) (.lf 32579612 35646799))) (.spC (.spT (.lf 29849522 29849522) (.lf 32500304 35551599)) (.spT (.lf 29778003 29778003) (.lf 32436858 35472291))))) (.spC (.spC (.spC (.spT (.lf 29708157 29708157) (.lf 32374221 35409645)) (.spT (.lf 29639934 29639934) (.lf 32311052 35330683))) (.spC (.spT (.lf 29573284 29573284) (.lf 32263783 35267653)) (.spT (.lf 29508161 29508161) (.lf 32200829 35188960)))) (.spC (.spC (.spT (.lf 29444520 29444520) (.lf 32137913 35126067)) (.spT (.lf 29382317 29382317) (.lf 32090882 35063359))) (.spC (.spT (.lf 29321510 29321510) (.lf 32028312 35000819)) (.spT (.lf 29262059 29262059) (.lf 31981418 34953925)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29203926 29203926) (.lf 31919275 34876090)) (.spT (.lf 29147073 29147073) (.lf 31872541 34813778))) (.spC (.spT (.lf 29091465 29091465) (.lf 31825898 34767112)) (.spT (.lf 29037066 29037066) (.lf 31779301 34704982)))) (.spC (.spC (.spT (.lf 28983844 28983844) (.lf 31732802 34642958)) (.spT (.lf 28931767 28931767) (.lf 31686364 34596520))) (.spC (.spT (.lf 28880803 28880803) (.lf 31639963 34534670)) (.spT (.lf 28830922 28830922) (.lf 31593638 34488345))))) (.spC (.spC (.spC (.spT (.lf 28782096 28782096) (.lf 31562796 34442175)) (.spT (.lf 28734297 28734297) (.lf 31516607 34395985))) (.spC (.spT (.lf 28687498 28687498) (.lf 31470493 34334482)) (.spT (.lf 28641674 28641674) (.lf 31439775 34288405)))) (.spC (.spC (.spT (.lf 28596798 28596798) (.lf 31393810 34242530)) (.spT (.lf 28552847 28552847) (.lf 31363167 34196565))) (.spC (.spT (.lf 28509797 28509797) (.lf 31317277 34150683)) (.spT (.lf 28467625 28467625) (.lf 31286709 34120115)))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 52350477 58010174) (.lf 52350477 58010174)) (.lf 60097408 66696128)) (.spT (.lf 54706430 54706430) (.lf 59717045 66227988))) (.spC (.spT (.lf 54332429 54332429) (.lf 59396564 65820300)) (.spT (.lf 53984989 53984989) (.lf 59107389 65473290)))) (.spC (.spC (.spT (.lf 53661705 53661705) (.lf 58763711 65071427)) (.spT (.lf 53360450 53360450) (.lf 58534389 64784775))) (.spC (.spT (.lf 53079339 53079339) (.lf 58249963 64471740)) (.spT (.lf 52816689 52816689) (.lf 58022868 64159483))))) (.spC (.spC (.spC (.spT (.lf 52570999 52570999) (.lf 57829799 63912088)) (.spT (.lf 52340923 52340923) (.lf 57632524 63686631))) (.spC (.spT (.lf 52125251 52125251) (.lf 57407958 63433910)) (.spT (.lf 51922894 51922894) (.lf 57267938 63237883)))) (.spC (.spC (.spT (.lf 51732866 51732866) (.lf 57073212 62987475)) (.spT (.lf 51554276 51554276) (.lf 56961850 62820432))) (.spC (.spT (.lf 51386313 51386313) (.lf 56795349 62653984)) (.spT (.lf 51228242 51228242) (.lf 56684528 62487754)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51079390 51079390) (.lf 56533270 62311209)) (.spT (.lf 50939143 50939143) (.lf 56422961 62200900))) (.spC (.spT (.lf 50806941 50806941) (.lf 56312867 62063176)) (.spT (.lf 50682268 50682268) (.lf 56202989 61898358)))) (.spC (.spC (.spT (.lf 50564651 50564651) (.lf 56120953 61789040)) (.spT (.lf 50453654 50453654) (.lf 56038825 61679535))) (.spC (.spT (.lf 50348877 50348877) (.lf 55929521 61542908)) (.spT (.lf 50249948 50249948) (.lf 55874902 61460980))))) (.spC (.spC (.spC (.spT (.lf 50156526 50156526) (.lf 55793795 61352828)) (.spT (.lf 50068293 50068293) (.lf 55712106 61271139))) (.spC (.spT (.lf 49984955 49984955) (.lf 55657712 61189503)) (.spT (.lf 49906240 49906240) (.lf 55603386 61108013)))) (.spC (.spC (.spT (.lf 49831894 49831894) (.lf 55549152 61026576)) (.spT (.lf 49761680 49761680) (.lf 55494957 60945284))) (.spC (.spT (.lf 49695379 49695379) (.lf 55440763 60891063)) (.spT (.lf 49632786 49632786) (.lf 55386622 60809851))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 90719356 101476967) (.lf 90719356 101476967)) (.spC (.lf 120959141 137101919) (.lf 120959141 137101919))) (.spT (.lf 95308170 95308170) (.lf 105375517 118463778))) (.spC (.spT (.lf 94707162 94707162) (.lf 104965691 117848938)) (.spT (.lf 94200714 94200714) (.lf 104556866 117235701)))) (.spC (.spC (.spT (.lf 93773254 93773254) (.lf 104151505 116729816)) (.spT (.lf 93412358 93412358) (.lf 103897476 116323371))) (.spC (.spT (.lf 93107995 93107995) (.lf 103644438 116019626)) (.spT (.lf 92851984 92851984) (.lf 103492763 115716276))))) (.spC (.spC (.spC (.spT (.lf 92637592 92637592) (.lf 103345338 115470758)) (.spT (.lf 92459230 92459230) (.lf 103294901 115319447))) (.spC (.spT (.lf 92312221 92312221) (.lf 103194027 115168185)) (.spT (.lf 92192627 92192627) (.lf 103143664 115017096)))) (.spC (.spC (.spT (.lf 92097107 92097107) (.lf 103093399 114916418)) (.spT (.lf 92022814 92022814) (.lf 103093399 114866080))) (.spC (.spT (.lf 91967305 91967305) (.lf 103143738 114815766)) (.spT (.lf 91928474 91928474) (.lf 103143738 114765403)))))) = true) :=
  ⟨c4_B1a_sub_7, c4_B1a_sub_8, c4_B1a_sub_9⟩
