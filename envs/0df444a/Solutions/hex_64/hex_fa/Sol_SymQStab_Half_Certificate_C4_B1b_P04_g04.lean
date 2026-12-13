-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:00.519511+00:00
-- url     : https://prove2.me/submissions/31445107-e111-436a-8a44-6ff7316539ee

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_87_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42670943 42670943) (.lf 46391848 50149448)) (.spT (.lf 42522186 42522186) (.lf 46233514 49991114))) (.spT (.lf 42303639 42303639) (.lf 45963493 49698650))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 42020525 42020525) (.lf 45695392 49430549)) (.spT (.lf 41746500 41746500) (.lf 45428428 49163585))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41481175 41481175) (.lf 45119431 48854588)) (.spT (.lf 41224182 41224182) (.lf 44833865 48569022))) (.spC (.spT (.lf 40975174 40975174) (.lf 44572057 48285375)) (.spT (.lf 40733825 40733825) (.lf 44333239 48046558)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40499824 40499824) (.lf 43989938 47682924)) (.spT (.lf 40272878 40272878) (.lf 43775562 47468548))) (.spC (.spT (.lf 40052710 40052710) (.lf 43562560 47255546)) (.spT (.lf 39839057 39839057) (.lf 43308056 47001042)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39631669 39631669) (.lf 43097186 46790172)) (.spT (.lf 39430309 39430309) (.lf 42887161 46580147))) (.spC (.spT (.lf 39234754 39234754) (.lf 42678360 46371346)) (.spT (.lf 39044788 39044788) (.lf 42470376 46163362)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38860209 38860209) (.lf 42279575 45972561)) (.spT (.lf 38680824 38680824) (.lf 42073535 45766521))) (.spC (.spT (.lf 38506448 38506448) (.lf 41909503 45602489)) (.spT (.lf 38336906 38336906) (.lf 41705464 45398450)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38172030 38172030) (.lf 41522669 45215655)) (.spT (.lf 38011662 38011662) (.lf 41340552 45033538))) (.spC (.spT (.lf 37855648 37855648) (.lf 41159320 44852306)) (.spT (.lf 37703845 37703845) (.lf 40998855 44691841)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37556111 37556111) (.lf 40841409 44534395)) (.spT (.lf 37412316 37412316) (.lf 40682183 44375169))) (.spC (.spT (.lf 37272332 37272332) (.lf 40543441 44236427)) (.spT (.lf 37136038 37136038) (.lf 40385377 44078363)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_87_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37003317 37003317) (.lf 40247708 43960241)) (.spT (.lf 36874057 36874057) (.lf 40110411 43822944))) (.spC (.spT (.lf 36748153 36748153) (.lf 39973514 43686047)) (.spT (.lf 36625502 36625502) (.lf 39837152 43549685)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_87 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42670943 42670943) (.lf 46391848 50149448)) (.spT (.lf 42522186 42522186) (.lf 46233514 49991114))) (.spT (.lf 42303639 42303639) (.lf 45963493 49698650))) (.spC (.spT (.lf 42020525 42020525) (.lf 45695392 49430549)) (.spT (.lf 41746500 41746500) (.lf 45428428 49163585)))) (.spC (.spC (.spT (.lf 41481175 41481175) (.lf 45119431 48854588)) (.spT (.lf 41224182 41224182) (.lf 44833865 48569022))) (.spC (.spT (.lf 40975174 40975174) (.lf 44572057 48285375)) (.spT (.lf 40733825 40733825) (.lf 44333239 48046558))))) (.spC (.spC (.spC (.spT (.lf 40499824 40499824) (.lf 43989938 47682924)) (.spT (.lf 40272878 40272878) (.lf 43775562 47468548))) (.spC (.spT (.lf 40052710 40052710) (.lf 43562560 47255546)) (.spT (.lf 39839057 39839057) (.lf 43308056 47001042)))) (.spC (.spC (.spT (.lf 39631669 39631669) (.lf 43097186 46790172)) (.spT (.lf 39430309 39430309) (.lf 42887161 46580147))) (.spC (.spT (.lf 39234754 39234754) (.lf 42678360 46371346)) (.spT (.lf 39044788 39044788) (.lf 42470376 46163362)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38860209 38860209) (.lf 42279575 45972561)) (.spT (.lf 38680824 38680824) (.lf 42073535 45766521))) (.spC (.spT (.lf 38506448 38506448) (.lf 41909503 45602489)) (.spT (.lf 38336906 38336906) (.lf 41705464 45398450)))) (.spC (.spC (.spT (.lf 38172030 38172030) (.lf 41522669 45215655)) (.spT (.lf 38011662 38011662) (.lf 41340552 45033538))) (.spC (.spT (.lf 37855648 37855648) (.lf 41159320 44852306)) (.spT (.lf 37703845 37703845) (.lf 40998855 44691841))))) (.spC (.spC (.spC (.spT (.lf 37556111 37556111) (.lf 40841409 44534395)) (.spT (.lf 37412316 37412316) (.lf 40682183 44375169))) (.spC (.spT (.lf 37272332 37272332) (.lf 40543441 44236427)) (.spT (.lf 37136038 37136038) (.lf 40385377 44078363)))) (.spC (.spC (.spT (.lf 37003317 37003317) (.lf 40247708 43960241)) (.spT (.lf 36874057 36874057) (.lf 40110411 43822944))) (.spC (.spT (.lf 36748153 36748153) (.lf 39973514 43686047)) (.spT (.lf 36625502 36625502) (.lf 39837152 43549685))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B1b_sub_87_p0 c4_B1b_sub_87_p1) c4_B1b_sub_87_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B1b_sub_87_p3 c4_B1b_sub_87_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B1b_sub_87_p5 c4_B1b_sub_87_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B1b_sub_87_p7 c4_B1b_sub_87_p8)))

private theorem c4_B1b_sub_88_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36506005 36506005) (.lf 39715202 43438494)) (.spT (.lf 36389569 36389569) (.lf 39579655 43302948))) (.spC (.spT (.lf 36276103 36276103) (.lf 39483175 43167740)) (.spT (.lf 36165521 36165521) (.lf 39386922 43052236)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36057739 36057739) (.lf 39271490 42898340)) (.spT (.lf 35952676 35952676) (.lf 39194863 42783399))) (.spC (.spT (.lf 35850257 35850257) (.lf 39080295 42668868)) (.spT (.lf 35750406 35750406) (.lf 39004041 42535423)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35653053 35653053) (.lf 45962097 45962097)) (.spT (.lf 35558129 35558129) (.lf 45856626 45856626))) (.spC (.spT (.lf 35465568 35465568) (.lf 45753969 45753969)) (.spT (.lf 35375306 35375306) (.lf 45654051 45654051)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35287282 35287282) (.lf 45556798 45556798)) (.spT (.lf 35201436 35201436) (.lf 45462139 45462139))) (.spC (.spT (.lf 35117713 35117713) (.lf 45370008 45370008)) (.spT (.lf 35036056 35036056) (.lf 45280338 45280338)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34956413 34956413) (.lf 45193066 45193066)) (.spT (.lf 34878733 34878733) (.lf 45108132 45108132))) (.spC (.spT (.lf 34802966 34802966) (.lf 45025476 45025476)) (.spT (.lf 34729064 34729064) (.lf 44945042 44945042)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34656982 34656982) (.lf 44866775 44866775)) (.spT (.lf 34586675 34586675) (.lf 44790622 44790622))) (.spC (.spT (.lf 34518099 34518099) (.lf 44716531 44716531)) (.spT (.lf 34451214 34451214) (.lf 44644453 44644453)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34385979 34385979) (.lf 44574340 44574340)) (.spT (.lf 34322354 34322354) (.lf 44506146 44506146))) (.spC (.spT (.lf 34260303 34260303) (.lf 44439826 44439826)) (.spT (.lf 34199789 34199789) (.lf 44375336 44375336)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_88_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34140776 34140776) (.lf 44312635 44312635)) (.spT (.lf 34083231 34083231) (.lf 44251682 44251682))) (.spC (.spT (.lf 34027120 34027120) (.lf 44192437 44192437)) (.spT (.lf 33972411 33972411) (.lf 44134862 44134862)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_88 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36506005 36506005) (.lf 39715202 43438494)) (.spT (.lf 36389569 36389569) (.lf 39579655 43302948))) (.spC (.spT (.lf 36276103 36276103) (.lf 39483175 43167740)) (.spT (.lf 36165521 36165521) (.lf 39386922 43052236)))) (.spC (.spC (.spT (.lf 36057739 36057739) (.lf 39271490 42898340)) (.spT (.lf 35952676 35952676) (.lf 39194863 42783399))) (.spC (.spT (.lf 35850257 35850257) (.lf 39080295 42668868)) (.spT (.lf 35750406 35750406) (.lf 39004041 42535423))))) (.spC (.spC (.spC (.spT (.lf 35653053 35653053) (.lf 45962097 45962097)) (.spT (.lf 35558129 35558129) (.lf 45856626 45856626))) (.spC (.spT (.lf 35465568 35465568) (.lf 45753969 45753969)) (.spT (.lf 35375306 35375306) (.lf 45654051 45654051)))) (.spC (.spC (.spT (.lf 35287282 35287282) (.lf 45556798 45556798)) (.spT (.lf 35201436 35201436) (.lf 45462139 45462139))) (.spC (.spT (.lf 35117713 35117713) (.lf 45370008 45370008)) (.spT (.lf 35036056 35036056) (.lf 45280338 45280338)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34956413 34956413) (.lf 45193066 45193066)) (.spT (.lf 34878733 34878733) (.lf 45108132 45108132))) (.spC (.spT (.lf 34802966 34802966) (.lf 45025476 45025476)) (.spT (.lf 34729064 34729064) (.lf 44945042 44945042)))) (.spC (.spC (.spT (.lf 34656982 34656982) (.lf 44866775 44866775)) (.spT (.lf 34586675 34586675) (.lf 44790622 44790622))) (.spC (.spT (.lf 34518099 34518099) (.lf 44716531 44716531)) (.spT (.lf 34451214 34451214) (.lf 44644453 44644453))))) (.spC (.spC (.spC (.spT (.lf 34385979 34385979) (.lf 44574340 44574340)) (.spT (.lf 34322354 34322354) (.lf 44506146 44506146))) (.spC (.spT (.lf 34260303 34260303) (.lf 44439826 44439826)) (.spT (.lf 34199789 34199789) (.lf 44375336 44375336)))) (.spC (.spC (.spT (.lf 34140776 34140776) (.lf 44312635 44312635)) (.spT (.lf 34083231 34083231) (.lf 44251682 44251682))) (.spC (.spT (.lf 34027120 34027120) (.lf 44192437 44192437)) (.spT (.lf 33972411 33972411) (.lf 44134862 44134862))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B1b_sub_88_p0 c4_B1b_sub_88_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B1b_sub_88_p2 c4_B1b_sub_88_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B1b_sub_88_p4 c4_B1b_sub_88_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B1b_sub_88_p6 c4_B1b_sub_88_p7)))

private theorem c4_B1b_sub_89_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 67765978 73638506) (.lf 67765978 73638506)) (.lf 93341978 93341978)) (.spT (.spC (.lf 67108056 72837091) (.lf 67108056 72837091)) (.lf 92355210 92355210))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 66390704 72054740) (.lf 66390704 72054740)) (.lf 91434954 91434954)) (.spT (.spC (.lf 65415903 71089135) (.lf 65415903 71089135)) (.lf 90575688 90575688))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 64785152 70470160) (.lf 64785152 70470160)) (.lf 89772486 89772486)) (.spT (.spC (.lf 64186748 69879916) (.lf 64186748 69879916)) (.lf 89020947 89020947))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 63626037 69326851) (.lf 63626037 69326851)) (.lf 88317118 88317118)) (.spT (.spC (.lf 63069271 68777677) (.lf 63069271 68777677)) (.lf 87657446 87657446))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 62567276 68284479) (.lf 62567276 68284479)) (.lf 87038723 87038723)) (.spT (.spC (.lf 62049939 67774197) (.lf 62049939 67774197)) (.lf 86458051 86458051))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61687755 67311906) (.lf 61687755 67311906)) (.lf 85912798 85912798)) (.spT (.spC (.lf 61237699 66869010) (.lf 61237699 66869010)) (.lf 85400575 85400575))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60909865 66580664) (.lf 60909865 66580664)) (.lf 84919204 84919204)) (.spT (.spC (.lf 60495109 66172507) (.lf 60495109 66172507)) (.lf 84466697 84466697))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_89_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 60034203 65614077) (.lf 60034203 65614077)) (.lf 84041238 84041238)) (.spT (.spC (.lf 59712852 65332654) (.lf 59712852 65332654)) (.lf 83641160 83641160))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_89 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67765978 73638506) (.lf 67765978 73638506)) (.lf 93341978 93341978)) (.spT (.spC (.lf 67108056 72837091) (.lf 67108056 72837091)) (.lf 92355210 92355210))) (.spC (.spT (.spC (.lf 66390704 72054740) (.lf 66390704 72054740)) (.lf 91434954 91434954)) (.spT (.spC (.lf 65415903 71089135) (.lf 65415903 71089135)) (.lf 90575688 90575688)))) (.spC (.spC (.spT (.spC (.lf 64785152 70470160) (.lf 64785152 70470160)) (.lf 89772486 89772486)) (.spT (.spC (.lf 64186748 69879916) (.lf 64186748 69879916)) (.lf 89020947 89020947))) (.spC (.spT (.spC (.lf 63626037 69326851) (.lf 63626037 69326851)) (.lf 88317118 88317118)) (.spT (.spC (.lf 63069271 68777677) (.lf 63069271 68777677)) (.lf 87657446 87657446))))) (.spC (.spC (.spC (.spT (.spC (.lf 62567276 68284479) (.lf 62567276 68284479)) (.lf 87038723 87038723)) (.spT (.spC (.lf 62049939 67774197) (.lf 62049939 67774197)) (.lf 86458051 86458051))) (.spC (.spT (.spC (.lf 61687755 67311906) (.lf 61687755 67311906)) (.lf 85912798 85912798)) (.spT (.spC (.lf 61237699 66869010) (.lf 61237699 66869010)) (.lf 85400575 85400575)))) (.spC (.spC (.spT (.spC (.lf 60909865 66580664) (.lf 60909865 66580664)) (.lf 84919204 84919204)) (.spT (.spC (.lf 60495109 66172507) (.lf 60495109 66172507)) (.lf 84466697 84466697))) (.spC (.spT (.spC (.lf 60034203 65614077) (.lf 60034203 65614077)) (.lf 84041238 84041238)) (.spT (.spC (.lf 59712852 65332654) (.lf 59712852 65332654)) (.lf 83641160 83641160)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B1b_sub_89_p0 c4_B1b_sub_89_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B1b_sub_89_p2 c4_B1b_sub_89_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B1b_sub_89_p4 c4_B1b_sub_89_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B1b_sub_89_p6 c4_B1b_sub_89_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42670943 42670943) (.lf 46391848 50149448)) (.spT (.lf 42522186 42522186) (.lf 46233514 49991114))) (.spT (.lf 42303639 42303639) (.lf 45963493 49698650))) (.spC (.spT (.lf 42020525 42020525) (.lf 45695392 49430549)) (.spT (.lf 41746500 41746500) (.lf 45428428 49163585)))) (.spC (.spC (.spT (.lf 41481175 41481175) (.lf 45119431 48854588)) (.spT (.lf 41224182 41224182) (.lf 44833865 48569022))) (.spC (.spT (.lf 40975174 40975174) (.lf 44572057 48285375)) (.spT (.lf 40733825 40733825) (.lf 44333239 48046558))))) (.spC (.spC (.spC (.spT (.lf 40499824 40499824) (.lf 43989938 47682924)) (.spT (.lf 40272878 40272878) (.lf 43775562 47468548))) (.spC (.spT (.lf 40052710 40052710) (.lf 43562560 47255546)) (.spT (.lf 39839057 39839057) (.lf 43308056 47001042)))) (.spC (.spC (.spT (.lf 39631669 39631669) (.lf 43097186 46790172)) (.spT (.lf 39430309 39430309) (.lf 42887161 46580147))) (.spC (.spT (.lf 39234754 39234754) (.lf 42678360 46371346)) (.spT (.lf 39044788 39044788) (.lf 42470376 46163362)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38860209 38860209) (.lf 42279575 45972561)) (.spT (.lf 38680824 38680824) (.lf 42073535 45766521))) (.spC (.spT (.lf 38506448 38506448) (.lf 41909503 45602489)) (.spT (.lf 38336906 38336906) (.lf 41705464 45398450)))) (.spC (.spC (.spT (.lf 38172030 38172030) (.lf 41522669 45215655)) (.spT (.lf 38011662 38011662) (.lf 41340552 45033538))) (.spC (.spT (.lf 37855648 37855648) (.lf 41159320 44852306)) (.spT (.lf 37703845 37703845) (.lf 40998855 44691841))))) (.spC (.spC (.spC (.spT (.lf 37556111 37556111) (.lf 40841409 44534395)) (.spT (.lf 37412316 37412316) (.lf 40682183 44375169))) (.spC (.spT (.lf 37272332 37272332) (.lf 40543441 44236427)) (.spT (.lf 37136038 37136038) (.lf 40385377 44078363)))) (.spC (.spC (.spT (.lf 37003317 37003317) (.lf 40247708 43960241)) (.spT (.lf 36874057 36874057) (.lf 40110411 43822944))) (.spC (.spT (.lf 36748153 36748153) (.lf 39973514 43686047)) (.spT (.lf 36625502 36625502) (.lf 39837152 43549685))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36506005 36506005) (.lf 39715202 43438494)) (.spT (.lf 36389569 36389569) (.lf 39579655 43302948))) (.spC (.spT (.lf 36276103 36276103) (.lf 39483175 43167740)) (.spT (.lf 36165521 36165521) (.lf 39386922 43052236)))) (.spC (.spC (.spT (.lf 36057739 36057739) (.lf 39271490 42898340)) (.spT (.lf 35952676 35952676) (.lf 39194863 42783399))) (.spC (.spT (.lf 35850257 35850257) (.lf 39080295 42668868)) (.spT (.lf 35750406 35750406) (.lf 39004041 42535423))))) (.spC (.spC (.spC (.spT (.lf 35653053 35653053) (.lf 45962097 45962097)) (.spT (.lf 35558129 35558129) (.lf 45856626 45856626))) (.spC (.spT (.lf 35465568 35465568) (.lf 45753969 45753969)) (.spT (.lf 35375306 35375306) (.lf 45654051 45654051)))) (.spC (.spC (.spT (.lf 35287282 35287282) (.lf 45556798 45556798)) (.spT (.lf 35201436 35201436) (.lf 45462139 45462139))) (.spC (.spT (.lf 35117713 35117713) (.lf 45370008 45370008)) (.spT (.lf 35036056 35036056) (.lf 45280338 45280338)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34956413 34956413) (.lf 45193066 45193066)) (.spT (.lf 34878733 34878733) (.lf 45108132 45108132))) (.spC (.spT (.lf 34802966 34802966) (.lf 45025476 45025476)) (.spT (.lf 34729064 34729064) (.lf 44945042 44945042)))) (.spC (.spC (.spT (.lf 34656982 34656982) (.lf 44866775 44866775)) (.spT (.lf 34586675 34586675) (.lf 44790622 44790622))) (.spC (.spT (.lf 34518099 34518099) (.lf 44716531 44716531)) (.spT (.lf 34451214 34451214) (.lf 44644453 44644453))))) (.spC (.spC (.spC (.spT (.lf 34385979 34385979) (.lf 44574340 44574340)) (.spT (.lf 34322354 34322354) (.lf 44506146 44506146))) (.spC (.spT (.lf 34260303 34260303) (.lf 44439826 44439826)) (.spT (.lf 34199789 34199789) (.lf 44375336 44375336)))) (.spC (.spC (.spT (.lf 34140776 34140776) (.lf 44312635 44312635)) (.spT (.lf 34083231 34083231) (.lf 44251682 44251682))) (.spC (.spT (.lf 34027120 34027120) (.lf 44192437 44192437)) (.spT (.lf 33972411 33972411) (.lf 44134862 44134862))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67765978 73638506) (.lf 67765978 73638506)) (.lf 93341978 93341978)) (.spT (.spC (.lf 67108056 72837091) (.lf 67108056 72837091)) (.lf 92355210 92355210))) (.spC (.spT (.spC (.lf 66390704 72054740) (.lf 66390704 72054740)) (.lf 91434954 91434954)) (.spT (.spC (.lf 65415903 71089135) (.lf 65415903 71089135)) (.lf 90575688 90575688)))) (.spC (.spC (.spT (.spC (.lf 64785152 70470160) (.lf 64785152 70470160)) (.lf 89772486 89772486)) (.spT (.spC (.lf 64186748 69879916) (.lf 64186748 69879916)) (.lf 89020947 89020947))) (.spC (.spT (.spC (.lf 63626037 69326851) (.lf 63626037 69326851)) (.lf 88317118 88317118)) (.spT (.spC (.lf 63069271 68777677) (.lf 63069271 68777677)) (.lf 87657446 87657446))))) (.spC (.spC (.spC (.spT (.spC (.lf 62567276 68284479) (.lf 62567276 68284479)) (.lf 87038723 87038723)) (.spT (.spC (.lf 62049939 67774197) (.lf 62049939 67774197)) (.lf 86458051 86458051))) (.spC (.spT (.spC (.lf 61687755 67311906) (.lf 61687755 67311906)) (.lf 85912798 85912798)) (.spT (.spC (.lf 61237699 66869010) (.lf 61237699 66869010)) (.lf 85400575 85400575)))) (.spC (.spC (.spT (.spC (.lf 60909865 66580664) (.lf 60909865 66580664)) (.lf 84919204 84919204)) (.spT (.spC (.lf 60495109 66172507) (.lf 60495109 66172507)) (.lf 84466697 84466697))) (.spC (.spT (.spC (.lf 60034203 65614077) (.lf 60034203 65614077)) (.lf 84041238 84041238)) (.spT (.spC (.lf 59712852 65332654) (.lf 59712852 65332654)) (.lf 83641160 83641160)))))) = true) :=
  ⟨c4_B1b_sub_87, c4_B1b_sub_88, c4_B1b_sub_89⟩
