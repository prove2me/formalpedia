-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:04.144917+00:00
-- url     : https://prove2.me/submissions/8390d40c-9feb-4fbd-bf94-1cc5008232e4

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

private theorem c4_B6_sub_96_p0 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16800272 18604134) (.lf 19638674 21749390)) (.spT (.lf 16792065 18576889) (.lf 19629080 21720609))) (.lf 31031396 34379408)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p1 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16775686 18545045) (.lf 19609935 21685698)) (.spT (.lf 16690927 18517839) (.lf 19600355 21656959))) (.lf 30985984 34258914)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p2 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16751165 18493204) (.lf 19581270 21629267)) (.spT (.lf 16666529 18456473) (.lf 19571704 21591004))) (.lf 30940690 34163454)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p3 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16657018 18438157) (.lf 19560535 21570899)) (.spT (.lf 16640783 18412613) (.lf 19541470 21542302))) (.lf 30910475 34083313)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p4 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16634009 18380902) (.lf 19533515 21509316)) (.spT (.lf 16617765 18355343) (.lf 19514440 21480703))) (.lf 30899364 33997292)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p5 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16608281 18327510) (.lf 19503303 21451086)) (.spT (.lf 16600188 18300519) (.lf 19493799 21422572))) (.lf 30869189 33917386)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p6 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16583961 18276700) (.lf 19474743 21395702)) (.spT (.lf 16575875 18249735) (.lf 19465248 21367216))) (.lf 30740801 33800709)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p7 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16567766 18226366) (.lf 19455725 21342322)) (.spT (.lf 16627543 18191478) (.lf 19436762 21304397))) (.lf 30793884 33718066)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p8 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16619545 18167139) (.lf 19427414 21278561)) (.spT (.lf 16619545 18148204) (.lf 19427414 21259626))) (.lf 30749074 33636296)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p9 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16603315 18124475) (.lf 19408442 21232858)) (.spT (.lf 16587133 18099129) (.lf 19389525 21204483))) (.lf 30719046 33569067)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p10 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16587085 18079000) (.lf 19389469 21184345)) (.spT (.lf 16570918 18053680) (.lf 19370571 21155998))) (.lf 30689017 33489597)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p11 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16562811 18028746) (.lf 19361095 21129547)) (.spT (.lf 16554740 18001952) (.lf 19351659 21101241))) (.lf 30644106 33407356)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p12 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16546708 18052370) (.lf 19342270 21074600)) (.spT (.lf 16538644 17959472) (.lf 19332844 21055747))) (.lf 30516814 33340471)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p13 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16522513 17998871) (.lf 19313987 21016682)) (.spT (.lf 16522513 17989450) (.lf 19313987 21007260))) (.lf 30599371 33276567)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p14 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16508881 17959283) (.lf 19298052 20974604)) (.spT (.lf 16508881 17940382) (.lf 19298052 20955703))) (.lf 30539664 33191572)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_96_p15 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16490242 17917051) (.lf 19276265 20928967)) (.spT (.lf 16482206 17890337) (.lf 19266871 20900786))) (.lf 30509841 33124800)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_96 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16800272 18604134) (.lf 19638674 21749390)) (.spT (.lf 16792065 18576889) (.lf 19629080 21720609))) (.lf 31031396 34379408)) (.spT (.spC (.spT (.lf 16775686 18545045) (.lf 19609935 21685698)) (.spT (.lf 16690927 18517839) (.lf 19600355 21656959))) (.lf 30985984 34258914))) (.spC (.spT (.spC (.spT (.lf 16751165 18493204) (.lf 19581270 21629267)) (.spT (.lf 16666529 18456473) (.lf 19571704 21591004))) (.lf 30940690 34163454)) (.spT (.spC (.spT (.lf 16657018 18438157) (.lf 19560535 21570899)) (.spT (.lf 16640783 18412613) (.lf 19541470 21542302))) (.lf 30910475 34083313)))) (.spC (.spC (.spT (.spC (.spT (.lf 16634009 18380902) (.lf 19533515 21509316)) (.spT (.lf 16617765 18355343) (.lf 19514440 21480703))) (.lf 30899364 33997292)) (.spT (.spC (.spT (.lf 16608281 18327510) (.lf 19503303 21451086)) (.spT (.lf 16600188 18300519) (.lf 19493799 21422572))) (.lf 30869189 33917386))) (.spC (.spT (.spC (.spT (.lf 16583961 18276700) (.lf 19474743 21395702)) (.spT (.lf 16575875 18249735) (.lf 19465248 21367216))) (.lf 30740801 33800709)) (.spT (.spC (.spT (.lf 16567766 18226366) (.lf 19455725 21342322)) (.spT (.lf 16627543 18191478) (.lf 19436762 21304397))) (.lf 30793884 33718066))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16619545 18167139) (.lf 19427414 21278561)) (.spT (.lf 16619545 18148204) (.lf 19427414 21259626))) (.lf 30749074 33636296)) (.spT (.spC (.spT (.lf 16603315 18124475) (.lf 19408442 21232858)) (.spT (.lf 16587133 18099129) (.lf 19389525 21204483))) (.lf 30719046 33569067))) (.spC (.spT (.spC (.spT (.lf 16587085 18079000) (.lf 19389469 21184345)) (.spT (.lf 16570918 18053680) (.lf 19370571 21155998))) (.lf 30689017 33489597)) (.spT (.spC (.spT (.lf 16562811 18028746) (.lf 19361095 21129547)) (.spT (.lf 16554740 18001952) (.lf 19351659 21101241))) (.lf 30644106 33407356)))) (.spC (.spC (.spT (.spC (.spT (.lf 16546708 18052370) (.lf 19342270 21074600)) (.spT (.lf 16538644 17959472) (.lf 19332844 21055747))) (.lf 30516814 33340471)) (.spT (.spC (.spT (.lf 16522513 17998871) (.lf 19313987 21016682)) (.spT (.lf 16522513 17989450) (.lf 19313987 21007260))) (.lf 30599371 33276567))) (.spC (.spT (.spC (.spT (.lf 16508881 17959283) (.lf 19298052 20974604)) (.spT (.lf 16508881 17940382) (.lf 19298052 20955703))) (.lf 30539664 33191572)) (.spT (.spC (.spT (.lf 16490242 17917051) (.lf 19276265 20928967)) (.spT (.lf 16482206 17890337) (.lf 19266871 20900786))) (.lf 30509841 33124800)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p0 c4_B6_sub_96_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p2 c4_B6_sub_96_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p4 c4_B6_sub_96_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p6 c4_B6_sub_96_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p8 c4_B6_sub_96_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p10 c4_B6_sub_96_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p12 c4_B6_sub_96_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B6_sub_96_p14 c4_B6_sub_96_p15))))

private theorem c4_B6_sub_97_p0 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 49668547 49668547) (.lf 49475763 56027071)) (.spT (.lf 49536653 49536653) (.lf 49379225 55833995))) (.spC (.spT (.lf 49406944 49406944) (.lf 49282875 55665382)) (.spT (.lf 49279390 49279390) (.lf 49186714 55497099)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p1 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 49153957 49153957) (.lf 49090972 55305523)) (.spT (.lf 49030615 49030615) (.lf 49019132 55137896))) (.spC (.spT (.lf 48909334 48909334) (.lf 48923415 54946438)) (.spT (.lf 48790084 48790084) (.lf 48851785 54779301)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p2 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 48672836 48672836) (.lf 48755711 54635510)) (.spT (.lf 48557562 48557562) (.lf 48684361 54445244))) (.spC (.spT (.lf 48444236 48444236) (.lf 48613011 54278877)) (.spT (.lf 48332829 48332829) (.lf 48518156 54112881)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p3 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 48223317 48223317) (.lf 48447315 53971106)) (.spT (.lf 48115673 48115673) (.lf 48376382 53829239))) (.spC (.spT (.lf 48009874 48009874) (.lf 48282081 53640499)) (.spT (.lf 47905894 47905894) (.lf 48234930 53499048)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p4 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47803711 47803711) (.lf 48142595 53360416)) (.spT (.lf 47703301 47703301) (.lf 48095627 53196026))) (.spC (.spT (.lf 47604643 47604643) (.lf 48001781 53055259)) (.spT (.lf 47507713 47507713) (.lf 47954905 52891190)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p5 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47412492 47412492) (.lf 47908210 52774477)) (.spT (.lf 47318958 47318958) (.lf 47814731 52634258))) (.spC (.spT (.lf 47227090 47227090) (.lf 47767991 52470806)) (.spT (.lf 47136870 47136870) (.lf 47721388 52354298)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p6 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47048278 47048278) (.lf 47628679 52215868)) (.spT (.lf 46961295 46961295) (.lf 47582166 52099587))) (.spC (.spT (.lf 46875902 46875902) (.lf 47535745 51960208)) (.spT (.lf 46792082 46792082) (.lf 47489323 51820943)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_97_p7 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46709818 46709818) (.lf 47443082 51705454)) (.spT (.lf 46629092 46629092) (.lf 47396796 51589739))) (.spC (.spT (.lf 46549888 46549888) (.lf 47327412 51451017)) (.spT (.lf 46472189 46472189) (.lf 47281217 51335528)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_97 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 49668547 49668547) (.lf 49475763 56027071)) (.spT (.lf 49536653 49536653) (.lf 49379225 55833995))) (.spC (.spT (.lf 49406944 49406944) (.lf 49282875 55665382)) (.spT (.lf 49279390 49279390) (.lf 49186714 55497099)))) (.spC (.spC (.spT (.lf 49153957 49153957) (.lf 49090972 55305523)) (.spT (.lf 49030615 49030615) (.lf 49019132 55137896))) (.spC (.spT (.lf 48909334 48909334) (.lf 48923415 54946438)) (.spT (.lf 48790084 48790084) (.lf 48851785 54779301))))) (.spC (.spC (.spC (.spT (.lf 48672836 48672836) (.lf 48755711 54635510)) (.spT (.lf 48557562 48557562) (.lf 48684361 54445244))) (.spC (.spT (.lf 48444236 48444236) (.lf 48613011 54278877)) (.spT (.lf 48332829 48332829) (.lf 48518156 54112881)))) (.spC (.spC (.spT (.lf 48223317 48223317) (.lf 48447315 53971106)) (.spT (.lf 48115673 48115673) (.lf 48376382 53829239))) (.spC (.spT (.lf 48009874 48009874) (.lf 48282081 53640499)) (.spT (.lf 47905894 47905894) (.lf 48234930 53499048)))))) (.spC (.spC (.spC (.spC (.spT (.lf 47803711 47803711) (.lf 48142595 53360416)) (.spT (.lf 47703301 47703301) (.lf 48095627 53196026))) (.spC (.spT (.lf 47604643 47604643) (.lf 48001781 53055259)) (.spT (.lf 47507713 47507713) (.lf 47954905 52891190)))) (.spC (.spC (.spT (.lf 47412492 47412492) (.lf 47908210 52774477)) (.spT (.lf 47318958 47318958) (.lf 47814731 52634258))) (.spC (.spT (.lf 47227090 47227090) (.lf 47767991 52470806)) (.spT (.lf 47136870 47136870) (.lf 47721388 52354298))))) (.spC (.spC (.spC (.spT (.lf 47048278 47048278) (.lf 47628679 52215868)) (.spT (.lf 46961295 46961295) (.lf 47582166 52099587))) (.spC (.spT (.lf 46875902 46875902) (.lf 47535745 51960208)) (.spT (.lf 46792082 46792082) (.lf 47489323 51820943)))) (.spC (.spC (.spT (.lf 46709818 46709818) (.lf 47443082 51705454)) (.spT (.lf 46629092 46629092) (.lf 47396796 51589739))) (.spC (.spT (.lf 46549888 46549888) (.lf 47327412 51451017)) (.spT (.lf 46472189 46472189) (.lf 47281217 51335528))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B6_sub_97_p0 c4_B6_sub_97_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B6_sub_97_p2 c4_B6_sub_97_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B6_sub_97_p4 c4_B6_sub_97_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B6_sub_97_p6 c4_B6_sub_97_p7)))

private theorem c4_B6_sub_98_p0 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72737322 82386310) (.lf 84447866 95746226)) (.spT (.lf 72489193 81937797) (.lf 84159788 95087764))) (.spC (.spT (.lf 72242029 81368167) (.lf 83872832 94473297)) (.spT (.lf 71960384 80806154) (.lf 83545842 93860191)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_98_p1 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71842090 80448420) (.lf 83219797 93288975)) (.spT (.lf 71632026 79918189) (.lf 82976464 92721198))) (.spC (.spT (.lf 71260373 79388591) (.lf 82733132 92154054)) (.spT (.lf 71052009 78942097) (.lf 82491222 91670235)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_98_p2 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71006916 78581931) (.lf 82252355 91112563)) (.spT (.lf 70799091 78137129) (.lf 82011617 90631086))) (.spC (.spT (.lf 70592479 77694455) (.lf 81772283 90151951)) (.spT (.lf 70454737 77240095) (.lf 81612727 89673284)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_98_p3 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70248926 76801462) (.lf 81374321 89198331)) (.spT (.lf 70111721 76428339) (.lf 81215387 88800996))) (.spC (.spT (.lf 69658687 75977927) (.lf 81057381 88326512)) (.spT (.lf 69804812 75928858) (.lf 80859872 87931496)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_98 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 72737322 82386310) (.lf 84447866 95746226)) (.spT (.lf 72489193 81937797) (.lf 84159788 95087764))) (.spC (.spT (.lf 72242029 81368167) (.lf 83872832 94473297)) (.spT (.lf 71960384 80806154) (.lf 83545842 93860191)))) (.spC (.spC (.spT (.lf 71842090 80448420) (.lf 83219797 93288975)) (.spT (.lf 71632026 79918189) (.lf 82976464 92721198))) (.spC (.spT (.lf 71260373 79388591) (.lf 82733132 92154054)) (.spT (.lf 71052009 78942097) (.lf 82491222 91670235))))) (.spC (.spC (.spC (.spT (.lf 71006916 78581931) (.lf 82252355 91112563)) (.spT (.lf 70799091 78137129) (.lf 82011617 90631086))) (.spC (.spT (.lf 70592479 77694455) (.lf 81772283 90151951)) (.spT (.lf 70454737 77240095) (.lf 81612727 89673284)))) (.spC (.spC (.spT (.lf 70248926 76801462) (.lf 81374321 89198331)) (.spT (.lf 70111721 76428339) (.lf 81215387 88800996))) (.spC (.spT (.lf 69658687 75977927) (.lf 81057381 88326512)) (.spT (.lf 69804812 75928858) (.lf 80859872 87931496)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B6_sub_98_p0 c4_B6_sub_98_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B6_sub_98_p2 c4_B6_sub_98_p3))

private theorem c4_B6_sub_99_p0 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 130475542 148097351) (.lf 153925063 174553222)) (.spT (.lf 129587090 146031510) (.lf 152876935 172307233))) (.spC (.spT (.lf 129295185 145163375) (.lf 151832878 170073456)) (.spT (.lf 128540544 143388699) (.lf 150946694 168153391)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_99_p1 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 127669265 141655624) (.lf 149923540 166252455)) (.spT (.lf 127047701 140023590) (.lf 149193630 164500670))) (.spC (.spT (.lf 126430481 138548607) (.lf 148468822 162906773)) (.spT (.lf 125937575 136907093) (.lf 147889996 161170296)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_99 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 130475542 148097351) (.lf 153925063 174553222)) (.spT (.lf 129587090 146031510) (.lf 152876935 172307233))) (.spC (.spT (.lf 129295185 145163375) (.lf 151832878 170073456)) (.spT (.lf 128540544 143388699) (.lf 150946694 168153391)))) (.spC (.spC (.spT (.lf 127669265 141655624) (.lf 149923540 166252455)) (.spT (.lf 127047701 140023590) (.lf 149193630 164500670))) (.spC (.spT (.lf 126430481 138548607) (.lf 148468822 162906773)) (.spT (.lf 125937575 136907093) (.lf 147889996 161170296))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B6_sub_99_p0 c4_B6_sub_99_p1)

theorem c4_B6_sub_100 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 245086127 277963598) (.lf 290472446 330157865)) (.spT (.lf 242230754 270393336) (.lf 287088301 321979515))) (.spC (.spT (.lf 239177589 264920790) (.lf 283469735 314749454)) (.spT (.lf 237319899 259801391) (.lf 281268029 308144334)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_101 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 466587379 529898223) (.lf 464764772 523974750)) (.lf 642371462 733894565)) (.spT (.spC (.lf 458803242 505230301) (.lf 455666892 501645900)) (.lf 628730369 700646496))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_102 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 813044489 931974627) (.lf 896186821 1029995061)) (.spT (.lf 796490362 889736092) (.lf 878885917 984147665))) (.spC (.lf 1205680768 1379825745) (.lf 1205680768 1379825745))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_103 :
    evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1509069329 1739908765) (.lf 1792825956 2075257505)) (.spT (.lf 2050420045 2394454325) (.spC (.lf 2293689677 2692249909) (.lf 2293689677 2692249909)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16800272 18604134) (.lf 19638674 21749390)) (.spT (.lf 16792065 18576889) (.lf 19629080 21720609))) (.lf 31031396 34379408)) (.spT (.spC (.spT (.lf 16775686 18545045) (.lf 19609935 21685698)) (.spT (.lf 16690927 18517839) (.lf 19600355 21656959))) (.lf 30985984 34258914))) (.spC (.spT (.spC (.spT (.lf 16751165 18493204) (.lf 19581270 21629267)) (.spT (.lf 16666529 18456473) (.lf 19571704 21591004))) (.lf 30940690 34163454)) (.spT (.spC (.spT (.lf 16657018 18438157) (.lf 19560535 21570899)) (.spT (.lf 16640783 18412613) (.lf 19541470 21542302))) (.lf 30910475 34083313)))) (.spC (.spC (.spT (.spC (.spT (.lf 16634009 18380902) (.lf 19533515 21509316)) (.spT (.lf 16617765 18355343) (.lf 19514440 21480703))) (.lf 30899364 33997292)) (.spT (.spC (.spT (.lf 16608281 18327510) (.lf 19503303 21451086)) (.spT (.lf 16600188 18300519) (.lf 19493799 21422572))) (.lf 30869189 33917386))) (.spC (.spT (.spC (.spT (.lf 16583961 18276700) (.lf 19474743 21395702)) (.spT (.lf 16575875 18249735) (.lf 19465248 21367216))) (.lf 30740801 33800709)) (.spT (.spC (.spT (.lf 16567766 18226366) (.lf 19455725 21342322)) (.spT (.lf 16627543 18191478) (.lf 19436762 21304397))) (.lf 30793884 33718066))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16619545 18167139) (.lf 19427414 21278561)) (.spT (.lf 16619545 18148204) (.lf 19427414 21259626))) (.lf 30749074 33636296)) (.spT (.spC (.spT (.lf 16603315 18124475) (.lf 19408442 21232858)) (.spT (.lf 16587133 18099129) (.lf 19389525 21204483))) (.lf 30719046 33569067))) (.spC (.spT (.spC (.spT (.lf 16587085 18079000) (.lf 19389469 21184345)) (.spT (.lf 16570918 18053680) (.lf 19370571 21155998))) (.lf 30689017 33489597)) (.spT (.spC (.spT (.lf 16562811 18028746) (.lf 19361095 21129547)) (.spT (.lf 16554740 18001952) (.lf 19351659 21101241))) (.lf 30644106 33407356)))) (.spC (.spC (.spT (.spC (.spT (.lf 16546708 18052370) (.lf 19342270 21074600)) (.spT (.lf 16538644 17959472) (.lf 19332844 21055747))) (.lf 30516814 33340471)) (.spT (.spC (.spT (.lf 16522513 17998871) (.lf 19313987 21016682)) (.spT (.lf 16522513 17989450) (.lf 19313987 21007260))) (.lf 30599371 33276567))) (.spC (.spT (.spC (.spT (.lf 16508881 17959283) (.lf 19298052 20974604)) (.spT (.lf 16508881 17940382) (.lf 19298052 20955703))) (.lf 30539664 33191572)) (.spT (.spC (.spT (.lf 16490242 17917051) (.lf 19276265 20928967)) (.spT (.lf 16482206 17890337) (.lf 19266871 20900786))) (.lf 30509841 33124800)))))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 49668547 49668547) (.lf 49475763 56027071)) (.spT (.lf 49536653 49536653) (.lf 49379225 55833995))) (.spC (.spT (.lf 49406944 49406944) (.lf 49282875 55665382)) (.spT (.lf 49279390 49279390) (.lf 49186714 55497099)))) (.spC (.spC (.spT (.lf 49153957 49153957) (.lf 49090972 55305523)) (.spT (.lf 49030615 49030615) (.lf 49019132 55137896))) (.spC (.spT (.lf 48909334 48909334) (.lf 48923415 54946438)) (.spT (.lf 48790084 48790084) (.lf 48851785 54779301))))) (.spC (.spC (.spC (.spT (.lf 48672836 48672836) (.lf 48755711 54635510)) (.spT (.lf 48557562 48557562) (.lf 48684361 54445244))) (.spC (.spT (.lf 48444236 48444236) (.lf 48613011 54278877)) (.spT (.lf 48332829 48332829) (.lf 48518156 54112881)))) (.spC (.spC (.spT (.lf 48223317 48223317) (.lf 48447315 53971106)) (.spT (.lf 48115673 48115673) (.lf 48376382 53829239))) (.spC (.spT (.lf 48009874 48009874) (.lf 48282081 53640499)) (.spT (.lf 47905894 47905894) (.lf 48234930 53499048)))))) (.spC (.spC (.spC (.spC (.spT (.lf 47803711 47803711) (.lf 48142595 53360416)) (.spT (.lf 47703301 47703301) (.lf 48095627 53196026))) (.spC (.spT (.lf 47604643 47604643) (.lf 48001781 53055259)) (.spT (.lf 47507713 47507713) (.lf 47954905 52891190)))) (.spC (.spC (.spT (.lf 47412492 47412492) (.lf 47908210 52774477)) (.spT (.lf 47318958 47318958) (.lf 47814731 52634258))) (.spC (.spT (.lf 47227090 47227090) (.lf 47767991 52470806)) (.spT (.lf 47136870 47136870) (.lf 47721388 52354298))))) (.spC (.spC (.spC (.spT (.lf 47048278 47048278) (.lf 47628679 52215868)) (.spT (.lf 46961295 46961295) (.lf 47582166 52099587))) (.spC (.spT (.lf 46875902 46875902) (.lf 47535745 51960208)) (.spT (.lf 46792082 46792082) (.lf 47489323 51820943)))) (.spC (.spC (.spT (.lf 46709818 46709818) (.lf 47443082 51705454)) (.spT (.lf 46629092 46629092) (.lf 47396796 51589739))) (.spC (.spT (.lf 46549888 46549888) (.lf 47327412 51451017)) (.spT (.lf 46472189 46472189) (.lf 47281217 51335528))))))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 72737322 82386310) (.lf 84447866 95746226)) (.spT (.lf 72489193 81937797) (.lf 84159788 95087764))) (.spC (.spT (.lf 72242029 81368167) (.lf 83872832 94473297)) (.spT (.lf 71960384 80806154) (.lf 83545842 93860191)))) (.spC (.spC (.spT (.lf 71842090 80448420) (.lf 83219797 93288975)) (.spT (.lf 71632026 79918189) (.lf 82976464 92721198))) (.spC (.spT (.lf 71260373 79388591) (.lf 82733132 92154054)) (.spT (.lf 71052009 78942097) (.lf 82491222 91670235))))) (.spC (.spC (.spC (.spT (.lf 71006916 78581931) (.lf 82252355 91112563)) (.spT (.lf 70799091 78137129) (.lf 82011617 90631086))) (.spC (.spT (.lf 70592479 77694455) (.lf 81772283 90151951)) (.spT (.lf 70454737 77240095) (.lf 81612727 89673284)))) (.spC (.spC (.spT (.lf 70248926 76801462) (.lf 81374321 89198331)) (.spT (.lf 70111721 76428339) (.lf 81215387 88800996))) (.spC (.spT (.lf 69658687 75977927) (.lf 81057381 88326512)) (.spT (.lf 69804812 75928858) (.lf 80859872 87931496)))))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 130475542 148097351) (.lf 153925063 174553222)) (.spT (.lf 129587090 146031510) (.lf 152876935 172307233))) (.spC (.spT (.lf 129295185 145163375) (.lf 151832878 170073456)) (.spT (.lf 128540544 143388699) (.lf 150946694 168153391)))) (.spC (.spC (.spT (.lf 127669265 141655624) (.lf 149923540 166252455)) (.spT (.lf 127047701 140023590) (.lf 149193630 164500670))) (.spC (.spT (.lf 126430481 138548607) (.lf 148468822 162906773)) (.spT (.lf 125937575 136907093) (.lf 147889996 161170296))))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 245086127 277963598) (.lf 290472446 330157865)) (.spT (.lf 242230754 270393336) (.lf 287088301 321979515))) (.spC (.spT (.lf 239177589 264920790) (.lf 283469735 314749454)) (.spT (.lf 237319899 259801391) (.lf 281268029 308144334)))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 466587379 529898223) (.lf 464764772 523974750)) (.lf 642371462 733894565)) (.spT (.spC (.lf 458803242 505230301) (.lf 455666892 501645900)) (.lf 628730369 700646496))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 813044489 931974627) (.lf 896186821 1029995061)) (.spT (.lf 796490362 889736092) (.lf 878885917 984147665))) (.spC (.lf 1205680768 1379825745) (.lf 1205680768 1379825745))) = true) ∧
    (evalC4Tree fn4_B6_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1509069329 1739908765) (.lf 1792825956 2075257505)) (.spT (.lf 2050420045 2394454325) (.spC (.lf 2293689677 2692249909) (.lf 2293689677 2692249909)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B6_sub_96, c4_B6_sub_97, c4_B6_sub_98, c4_B6_sub_99, c4_B6_sub_100, c4_B6_sub_101, c4_B6_sub_102, c4_B6_sub_103, c4_B6_bot_s2_1⟩
