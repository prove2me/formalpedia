-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:57.466435+00:00
-- url     : https://prove2.me/submissions/c32fc0fc-02fd-4fca-901f-febf5f205ad2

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_78_p0 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15197893 17992126) (.lf 17847067 21059590)) (.spT (.lf 15183036 17960233) (.lf 17829621 21024699))) (.lf 28098454 33233612)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p1 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15165823 17925801) (.lf 17809406 20986792)) (.spT (.lf 15143672 17886918) (.lf 17783395 20943439))) (.lf 28160698 33149100)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p2 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15121492 17856088) (.lf 17757349 20908133)) (.spT (.lf 15106740 17815755) (.lf 17740025 20864822))) (.lf 28133170 33075876)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p3 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15091998 17786502) (.lf 17722713 20832593)) (.spT (.lf 15084632 17753390) (.lf 17714064 20797995))) (.lf 28092000 32999828)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p4 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15062579 17713908) (.lf 17688166 20754062)) (.spT (.lf 15040504 17683800) (.lf 17662243 20719498))) (.lf 28064633 32926726)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p5 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15025823 17651643) (.lf 17645003 20684378)) (.spT (.lf 15011120 17611447) (.lf 17627738 20641215))) (.lf 28037240 32853793)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p6 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14996440 17581765) (.lf 17610498 20608569)) (.spT (.lf 14981752 17550233) (.lf 17593250 20574073))) (.lf 28009819 32791956)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p7 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14967128 17518167) (.lf 17576077 20539055)) (.spT (.lf 14937781 17481012) (.lf 17541614 20495977))) (.lf 27982479 32719165)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p8 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14938151 17389847) (.lf 17542049 20473410)) (.spT (.lf 14916172 17359971) (.lf 17516239 20438997))) (.lf 28119975 32822479)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p9 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14903268 17337470) (.lf 17501085 20413833)) (.spT (.lf 14896019 17296405) (.lf 17492573 20371272))) (.lf 28106245 32763820)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p10 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14820410 17205505) (.lf 17483986 20347159)) (.spT (.lf 14805993 17242776) (.lf 17466978 20313143))) (.lf 28078784 32702087)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p11 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14784354 17211739) (.lf 17441450 20277619)) (.spT (.lf 14769944 17180729) (.lf 17424450 20243620))) (.lf 28065073 32643515)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p12 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14694712 17089849) (.lf 17415954 20219279)) (.spT (.lf 14680375 17058920) (.lf 17398963 20185296))) (.lf 28051390 32596136)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p13 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14666046 17026525) (.lf 17381980 20149849)) (.spT (.lf 14651717 17004102) (.lf 17364998 20124375))) (.lf 28037700 32537649)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p14 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14644580 16981755) (.lf 17356539 20100508)) (.spT (.lf 14630265 16942387) (.lf 17339573 20058092))) (.lf 28010346 32476222)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_78_p15 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14615949 16926565) (.lf 17322607 20039221)) (.spT (.lf 14615949 16892633) (.lf 17322607 20005289))) (.lf 28010346 32431902)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_78 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15197893 17992126) (.lf 17847067 21059590)) (.spT (.lf 15183036 17960233) (.lf 17829621 21024699))) (.lf 28098454 33233612)) (.spT (.spC (.spT (.lf 15165823 17925801) (.lf 17809406 20986792)) (.spT (.lf 15143672 17886918) (.lf 17783395 20943439))) (.lf 28160698 33149100))) (.spC (.spT (.spC (.spT (.lf 15121492 17856088) (.lf 17757349 20908133)) (.spT (.lf 15106740 17815755) (.lf 17740025 20864822))) (.lf 28133170 33075876)) (.spT (.spC (.spT (.lf 15091998 17786502) (.lf 17722713 20832593)) (.spT (.lf 15084632 17753390) (.lf 17714064 20797995))) (.lf 28092000 32999828)))) (.spC (.spC (.spT (.spC (.spT (.lf 15062579 17713908) (.lf 17688166 20754062)) (.spT (.lf 15040504 17683800) (.lf 17662243 20719498))) (.lf 28064633 32926726)) (.spT (.spC (.spT (.lf 15025823 17651643) (.lf 17645003 20684378)) (.spT (.lf 15011120 17611447) (.lf 17627738 20641215))) (.lf 28037240 32853793))) (.spC (.spT (.spC (.spT (.lf 14996440 17581765) (.lf 17610498 20608569)) (.spT (.lf 14981752 17550233) (.lf 17593250 20574073))) (.lf 28009819 32791956)) (.spT (.spC (.spT (.lf 14967128 17518167) (.lf 17576077 20539055)) (.spT (.lf 14937781 17481012) (.lf 17541614 20495977))) (.lf 27982479 32719165))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14938151 17389847) (.lf 17542049 20473410)) (.spT (.lf 14916172 17359971) (.lf 17516239 20438997))) (.lf 28119975 32822479)) (.spT (.spC (.spT (.lf 14903268 17337470) (.lf 17501085 20413833)) (.spT (.lf 14896019 17296405) (.lf 17492573 20371272))) (.lf 28106245 32763820))) (.spC (.spT (.spC (.spT (.lf 14820410 17205505) (.lf 17483986 20347159)) (.spT (.lf 14805993 17242776) (.lf 17466978 20313143))) (.lf 28078784 32702087)) (.spT (.spC (.spT (.lf 14784354 17211739) (.lf 17441450 20277619)) (.spT (.lf 14769944 17180729) (.lf 17424450 20243620))) (.lf 28065073 32643515)))) (.spC (.spC (.spT (.spC (.spT (.lf 14694712 17089849) (.lf 17415954 20219279)) (.spT (.lf 14680375 17058920) (.lf 17398963 20185296))) (.lf 28051390 32596136)) (.spT (.spC (.spT (.lf 14666046 17026525) (.lf 17381980 20149849)) (.spT (.lf 14651717 17004102) (.lf 17364998 20124375))) (.lf 28037700 32537649))) (.spC (.spT (.spC (.spT (.lf 14644580 16981755) (.lf 17356539 20100508)) (.spT (.lf 14630265 16942387) (.lf 17339573 20058092))) (.lf 28010346 32476222)) (.spT (.spC (.spT (.lf 14615949 16926565) (.lf 17322607 20039221)) (.spT (.lf 14615949 16892633) (.lf 17322607 20005289))) (.lf 28010346 32431902)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p0 c4_B5_sub_78_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p2 c4_B5_sub_78_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p4 c4_B5_sub_78_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p6 c4_B5_sub_78_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p8 c4_B5_sub_78_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p10 c4_B5_sub_78_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p12 c4_B5_sub_78_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B5_sub_78_p14 c4_B5_sub_78_p15))))

private theorem c4_B5_sub_79_p0 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44451213 44451213) (.lf 43447349 52613558)) (.spT (.lf 44420830 44420830) (.lf 43447349 52571108))) (.spT (.lf 44376706 44376706) (.lf 43447370 52486312))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p1 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 44320529 44320529) (.lf 43426165 52401496)) (.spT (.lf 44267311 44267311) (.lf 43426165 52316679))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p2 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44216978 44216978) (.lf 43426165 52231862)) (.spT (.lf 44169456 44169456) (.lf 43426165 52147045))) (.spC (.spT (.lf 44124675 44124675) (.lf 43426165 52083433)) (.spT (.lf 44082567 44082567) (.lf 43426165 51998616)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p3 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44043067 44043067) (.lf 43447390 51934641)) (.spT (.lf 44006113 44006113) (.lf 43447390 51870997))) (.spC (.spT (.lf 43971645 43971645) (.lf 43468605 51807374)) (.spT (.lf 43939606 43939606) (.lf 43468605 51743700)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p4 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43909940 43909940) (.lf 43489819 51680046)) (.spT (.lf 43882593 43882593) (.lf 43489819 51616340))) (.spC (.spT (.lf 43857514 43857514) (.lf 43511055 51573838)) (.spT (.lf 43834655 43834655) (.lf 43532311 51510070)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p5 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43813966 43813966) (.lf 43552562 51467409)) (.spT (.lf 43795403 43795403) (.lf 43595093 51424877))) (.spC (.spT (.lf 43778921 43778921) (.lf 43616401 51382304)) (.spT (.lf 43764478 43764478) (.lf 43637708 51339689)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p6 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43752032 43752032) (.lf 43680282 51318402)) (.spT (.lf 43741545 43741545) (.lf 43701610 51275745))) (.spC (.spT (.lf 43732977 43732977) (.lf 43722938 51233026)) (.spT (.lf 43726293 43726293) (.lf 43765678 51211656)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p7 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43721457 43721457) (.lf 43808346 51190024)) (.spT (.lf 43718434 43718434) (.lf 43851149 51168623))) (.spC (.spT (.lf 43717193 43717193) (.lf 43872550 51125799)) (.spT (.lf 43717700 43717700) (.lf 43915415 51104367)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_79_p8 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43719925 43719925) (.lf 43958490 51082808)) (.spT (.lf 43723839 43723839) (.lf 44001439 51061334))) (.spC (.spT (.lf 43729413 43729413) (.lf 44065916 51061313)) (.spT (.lf 43736620 43736620) (.lf 44108970 51039786)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_79 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44451213 44451213) (.lf 43447349 52613558)) (.spT (.lf 44420830 44420830) (.lf 43447349 52571108))) (.spT (.lf 44376706 44376706) (.lf 43447370 52486312))) (.spC (.spT (.lf 44320529 44320529) (.lf 43426165 52401496)) (.spT (.lf 44267311 44267311) (.lf 43426165 52316679)))) (.spC (.spC (.spT (.lf 44216978 44216978) (.lf 43426165 52231862)) (.spT (.lf 44169456 44169456) (.lf 43426165 52147045))) (.spC (.spT (.lf 44124675 44124675) (.lf 43426165 52083433)) (.spT (.lf 44082567 44082567) (.lf 43426165 51998616))))) (.spC (.spC (.spC (.spT (.lf 44043067 44043067) (.lf 43447390 51934641)) (.spT (.lf 44006113 44006113) (.lf 43447390 51870997))) (.spC (.spT (.lf 43971645 43971645) (.lf 43468605 51807374)) (.spT (.lf 43939606 43939606) (.lf 43468605 51743700)))) (.spC (.spC (.spT (.lf 43909940 43909940) (.lf 43489819 51680046)) (.spT (.lf 43882593 43882593) (.lf 43489819 51616340))) (.spC (.spT (.lf 43857514 43857514) (.lf 43511055 51573838)) (.spT (.lf 43834655 43834655) (.lf 43532311 51510070)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43813966 43813966) (.lf 43552562 51467409)) (.spT (.lf 43795403 43795403) (.lf 43595093 51424877))) (.spC (.spT (.lf 43778921 43778921) (.lf 43616401 51382304)) (.spT (.lf 43764478 43764478) (.lf 43637708 51339689)))) (.spC (.spC (.spT (.lf 43752032 43752032) (.lf 43680282 51318402)) (.spT (.lf 43741545 43741545) (.lf 43701610 51275745))) (.spC (.spT (.lf 43732977 43732977) (.lf 43722938 51233026)) (.spT (.lf 43726293 43726293) (.lf 43765678 51211656))))) (.spC (.spC (.spC (.spT (.lf 43721457 43721457) (.lf 43808346 51190024)) (.spT (.lf 43718434 43718434) (.lf 43851149 51168623))) (.spC (.spT (.lf 43717193 43717193) (.lf 43872550 51125799)) (.spT (.lf 43717700 43717700) (.lf 43915415 51104367)))) (.spC (.spC (.spT (.lf 43719925 43719925) (.lf 43958490 51082808)) (.spT (.lf 43723839 43723839) (.lf 44001439 51061334))) (.spC (.spT (.lf 43729413 43729413) (.lf 44065916 51061313)) (.spT (.lf 43736620 43736620) (.lf 44108970 51039786))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B5_sub_79_p0 c4_B5_sub_79_p1) c4_B5_sub_79_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B5_sub_79_p3 c4_B5_sub_79_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B5_sub_79_p5 c4_B5_sub_79_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B5_sub_79_p7 c4_B5_sub_79_p8)))

private theorem c4_B5_sub_80_p0 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63389985 76594592) (.lf 73098361 88587292)) (.spT (.lf 63513915 76428236) (.lf 73241271 88444382))) (.spC (.spT (.lf 63606968 76303257) (.lf 73348576 88337008)) (.spT (.lf 63731322 76172182) (.lf 73491975 88229459)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_80_p1 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63855495 76076567) (.lf 73635166 88157336)) (.spT (.lf 63434864 75975064) (.lf 73815115 88085356))) (.spC (.spT (.lf 63590114 75909401) (.lf 73995769 88049331)) (.spT (.lf 63745515 75843567) (.lf 74176599 88013165)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_80_p2 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63930761 75806496) (.lf 74392158 88011459)) (.spT (.lf 64118333 75770686) (.lf 74610423 88011459))) (.spC (.spT (.lf 64306456 75734665) (.lf 74829330 88011352)) (.spT (.lf 64495130 75735237) (.lf 75048878 88047943)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_80_p3 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64715458 75730053) (.lf 75305260 88084822)) (.spT (.lf 64936977 75724587) (.lf 75563028 88121646))) (.spC (.spT (.lf 65159195 75756191) (.lf 75821609 88195673)) (.spT (.lf 65382343 75787779) (.lf 76081272 88269863)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_80 :
    evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 63389985 76594592) (.lf 73098361 88587292)) (.spT (.lf 63513915 76428236) (.lf 73241271 88444382))) (.spC (.spT (.lf 63606968 76303257) (.lf 73348576 88337008)) (.spT (.lf 63731322 76172182) (.lf 73491975 88229459)))) (.spC (.spC (.spT (.lf 63855495 76076567) (.lf 73635166 88157336)) (.spT (.lf 63434864 75975064) (.lf 73815115 88085356))) (.spC (.spT (.lf 63590114 75909401) (.lf 73995769 88049331)) (.spT (.lf 63745515 75843567) (.lf 74176599 88013165))))) (.spC (.spC (.spC (.spT (.lf 63930761 75806496) (.lf 74392158 88011459)) (.spT (.lf 64118333 75770686) (.lf 74610423 88011459))) (.spC (.spT (.lf 64306456 75734665) (.lf 74829330 88011352)) (.spT (.lf 64495130 75735237) (.lf 75048878 88047943)))) (.spC (.spC (.spT (.lf 64715458 75730053) (.lf 75305260 88084822)) (.spT (.lf 64936977 75724587) (.lf 75563028 88121646))) (.spC (.spT (.lf 65159195 75756191) (.lf 75821609 88195673)) (.spT (.lf 65382343 75787779) (.lf 76081272 88269863)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B5_sub_80_p0 c4_B5_sub_80_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B5_sub_80_p2 c4_B5_sub_80_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15197893 17992126) (.lf 17847067 21059590)) (.spT (.lf 15183036 17960233) (.lf 17829621 21024699))) (.lf 28098454 33233612)) (.spT (.spC (.spT (.lf 15165823 17925801) (.lf 17809406 20986792)) (.spT (.lf 15143672 17886918) (.lf 17783395 20943439))) (.lf 28160698 33149100))) (.spC (.spT (.spC (.spT (.lf 15121492 17856088) (.lf 17757349 20908133)) (.spT (.lf 15106740 17815755) (.lf 17740025 20864822))) (.lf 28133170 33075876)) (.spT (.spC (.spT (.lf 15091998 17786502) (.lf 17722713 20832593)) (.spT (.lf 15084632 17753390) (.lf 17714064 20797995))) (.lf 28092000 32999828)))) (.spC (.spC (.spT (.spC (.spT (.lf 15062579 17713908) (.lf 17688166 20754062)) (.spT (.lf 15040504 17683800) (.lf 17662243 20719498))) (.lf 28064633 32926726)) (.spT (.spC (.spT (.lf 15025823 17651643) (.lf 17645003 20684378)) (.spT (.lf 15011120 17611447) (.lf 17627738 20641215))) (.lf 28037240 32853793))) (.spC (.spT (.spC (.spT (.lf 14996440 17581765) (.lf 17610498 20608569)) (.spT (.lf 14981752 17550233) (.lf 17593250 20574073))) (.lf 28009819 32791956)) (.spT (.spC (.spT (.lf 14967128 17518167) (.lf 17576077 20539055)) (.spT (.lf 14937781 17481012) (.lf 17541614 20495977))) (.lf 27982479 32719165))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14938151 17389847) (.lf 17542049 20473410)) (.spT (.lf 14916172 17359971) (.lf 17516239 20438997))) (.lf 28119975 32822479)) (.spT (.spC (.spT (.lf 14903268 17337470) (.lf 17501085 20413833)) (.spT (.lf 14896019 17296405) (.lf 17492573 20371272))) (.lf 28106245 32763820))) (.spC (.spT (.spC (.spT (.lf 14820410 17205505) (.lf 17483986 20347159)) (.spT (.lf 14805993 17242776) (.lf 17466978 20313143))) (.lf 28078784 32702087)) (.spT (.spC (.spT (.lf 14784354 17211739) (.lf 17441450 20277619)) (.spT (.lf 14769944 17180729) (.lf 17424450 20243620))) (.lf 28065073 32643515)))) (.spC (.spC (.spT (.spC (.spT (.lf 14694712 17089849) (.lf 17415954 20219279)) (.spT (.lf 14680375 17058920) (.lf 17398963 20185296))) (.lf 28051390 32596136)) (.spT (.spC (.spT (.lf 14666046 17026525) (.lf 17381980 20149849)) (.spT (.lf 14651717 17004102) (.lf 17364998 20124375))) (.lf 28037700 32537649))) (.spC (.spT (.spC (.spT (.lf 14644580 16981755) (.lf 17356539 20100508)) (.spT (.lf 14630265 16942387) (.lf 17339573 20058092))) (.lf 28010346 32476222)) (.spT (.spC (.spT (.lf 14615949 16926565) (.lf 17322607 20039221)) (.spT (.lf 14615949 16892633) (.lf 17322607 20005289))) (.lf 28010346 32431902)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44451213 44451213) (.lf 43447349 52613558)) (.spT (.lf 44420830 44420830) (.lf 43447349 52571108))) (.spT (.lf 44376706 44376706) (.lf 43447370 52486312))) (.spC (.spT (.lf 44320529 44320529) (.lf 43426165 52401496)) (.spT (.lf 44267311 44267311) (.lf 43426165 52316679)))) (.spC (.spC (.spT (.lf 44216978 44216978) (.lf 43426165 52231862)) (.spT (.lf 44169456 44169456) (.lf 43426165 52147045))) (.spC (.spT (.lf 44124675 44124675) (.lf 43426165 52083433)) (.spT (.lf 44082567 44082567) (.lf 43426165 51998616))))) (.spC (.spC (.spC (.spT (.lf 44043067 44043067) (.lf 43447390 51934641)) (.spT (.lf 44006113 44006113) (.lf 43447390 51870997))) (.spC (.spT (.lf 43971645 43971645) (.lf 43468605 51807374)) (.spT (.lf 43939606 43939606) (.lf 43468605 51743700)))) (.spC (.spC (.spT (.lf 43909940 43909940) (.lf 43489819 51680046)) (.spT (.lf 43882593 43882593) (.lf 43489819 51616340))) (.spC (.spT (.lf 43857514 43857514) (.lf 43511055 51573838)) (.spT (.lf 43834655 43834655) (.lf 43532311 51510070)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43813966 43813966) (.lf 43552562 51467409)) (.spT (.lf 43795403 43795403) (.lf 43595093 51424877))) (.spC (.spT (.lf 43778921 43778921) (.lf 43616401 51382304)) (.spT (.lf 43764478 43764478) (.lf 43637708 51339689)))) (.spC (.spC (.spT (.lf 43752032 43752032) (.lf 43680282 51318402)) (.spT (.lf 43741545 43741545) (.lf 43701610 51275745))) (.spC (.spT (.lf 43732977 43732977) (.lf 43722938 51233026)) (.spT (.lf 43726293 43726293) (.lf 43765678 51211656))))) (.spC (.spC (.spC (.spT (.lf 43721457 43721457) (.lf 43808346 51190024)) (.spT (.lf 43718434 43718434) (.lf 43851149 51168623))) (.spC (.spT (.lf 43717193 43717193) (.lf 43872550 51125799)) (.spT (.lf 43717700 43717700) (.lf 43915415 51104367)))) (.spC (.spC (.spT (.lf 43719925 43719925) (.lf 43958490 51082808)) (.spT (.lf 43723839 43723839) (.lf 44001439 51061334))) (.spC (.spT (.lf 43729413 43729413) (.lf 44065916 51061313)) (.spT (.lf 43736620 43736620) (.lf 44108970 51039786))))))) = true) ∧
    (evalC4Tree fn4_B5_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 63389985 76594592) (.lf 73098361 88587292)) (.spT (.lf 63513915 76428236) (.lf 73241271 88444382))) (.spC (.spT (.lf 63606968 76303257) (.lf 73348576 88337008)) (.spT (.lf 63731322 76172182) (.lf 73491975 88229459)))) (.spC (.spC (.spT (.lf 63855495 76076567) (.lf 73635166 88157336)) (.spT (.lf 63434864 75975064) (.lf 73815115 88085356))) (.spC (.spT (.lf 63590114 75909401) (.lf 73995769 88049331)) (.spT (.lf 63745515 75843567) (.lf 74176599 88013165))))) (.spC (.spC (.spC (.spT (.lf 63930761 75806496) (.lf 74392158 88011459)) (.spT (.lf 64118333 75770686) (.lf 74610423 88011459))) (.spC (.spT (.lf 64306456 75734665) (.lf 74829330 88011352)) (.spT (.lf 64495130 75735237) (.lf 75048878 88047943)))) (.spC (.spC (.spT (.lf 64715458 75730053) (.lf 75305260 88084822)) (.spT (.lf 64936977 75724587) (.lf 75563028 88121646))) (.spC (.spT (.lf 65159195 75756191) (.lf 75821609 88195673)) (.spT (.lf 65382343 75787779) (.lf 76081272 88269863)))))) = true) :=
  ⟨c4_B5_sub_78, c4_B5_sub_79, c4_B5_sub_80⟩
