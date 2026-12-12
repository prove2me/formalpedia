-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:19.16386+00:00
-- url     : https://prove2.me/submissions/9dc16a1b-1bc9-40fd-a690-3863348648b6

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_101_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16947739 18736313) (.lf 19631770 21727090)) (.spT (.lf 16909396 18707499) (.lf 19631770 21698277))) (.lf 30434968 33695023)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16922893 18692091) (.lf 19602989 21678484)) (.spT (.lf 16922893 18653691) (.lf 19602989 21640084))) (.lf 30517928 33630976)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16921129 18644170) (.lf 19600946 21630252)) (.spT (.lf 16912891 18607453) (.lf 19591403 21592081))) (.lf 30488155 33551902)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16904633 18588918) (.lf 19581837 21572088)) (.spT (.lf 16896399 18561756) (.lf 19572299 21543474))) (.lf 30473268 33487918)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16888128 18537042) (.lf 19562719 21517300)) (.spT (.lf 16888128 18517994) (.lf 19562719 21498252))) (.lf 30428695 33406176)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16871684 18488514) (.lf 19543670 21465870)) (.spT (.lf 16871684 18469465) (.lf 19543670 21446821))) (.lf 30428695 33345221)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16795310 18433445) (.lf 19543633 21410795)) (.spT (.lf 16787133 18415865) (.lf 19534118 21391765))) (.lf 30399008 33278557)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16787109 18395917) (.lf 19534090 21371813)) (.spT (.lf 16846994 18379794) (.lf 19515070 21352793))) (.lf 30384165 33214760)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p8 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16817042 18358536) (.lf 19524548 21332978)) (.spT (.lf 16838764 18323409) (.lf 19505536 21294956))) (.lf 30369322 33151128)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p9 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16764318 18308118) (.lf 19507570 21279974)) (.spT (.lf 16764318 18289030) (.lf 19507570 21260887))) (.lf 30339664 33084494)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p10 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16756148 18261214) (.lf 19498063 21231622)) (.spT (.lf 16756148 18232597) (.lf 19498063 21203005))) (.lf 30324879 33020850)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p11 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16815842 18282074) (.lf 19478985 21173486)) (.spT (.lf 16815842 18262996) (.lf 19478985 21154407))) (.lf 30227683 32875057)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p12 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16807656 18247530) (.lf 19469502 21137534)) (.spT (.lf 16739793 18150965) (.lf 19479031 21118474))) (.lf 30198179 32808624)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p13 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16807676 18208771) (.lf 19469525 21098779)) (.spT (.lf 16731623 18113668) (.lf 19469525 21079728))) (.lf 30231967 32745123)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p14 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16798671 18161777) (.lf 19459095 21050236)) (.spT (.lf 16790469 18144184) (.lf 19449593 21031233))) (.lf 30183433 32696577)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_101_p15 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16790473 18124394) (.lf 19449598 21011443)) (.spT (.lf 16782275 18097313) (.lf 19440101 20982953))) (.lf 30168703 32633107)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_101 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16947739 18736313) (.lf 19631770 21727090)) (.spT (.lf 16909396 18707499) (.lf 19631770 21698277))) (.lf 30434968 33695023)) (.spT (.spC (.spT (.lf 16922893 18692091) (.lf 19602989 21678484)) (.spT (.lf 16922893 18653691) (.lf 19602989 21640084))) (.lf 30517928 33630976))) (.spC (.spT (.spC (.spT (.lf 16921129 18644170) (.lf 19600946 21630252)) (.spT (.lf 16912891 18607453) (.lf 19591403 21592081))) (.lf 30488155 33551902)) (.spT (.spC (.spT (.lf 16904633 18588918) (.lf 19581837 21572088)) (.spT (.lf 16896399 18561756) (.lf 19572299 21543474))) (.lf 30473268 33487918)))) (.spC (.spC (.spT (.spC (.spT (.lf 16888128 18537042) (.lf 19562719 21517300)) (.spT (.lf 16888128 18517994) (.lf 19562719 21498252))) (.lf 30428695 33406176)) (.spT (.spC (.spT (.lf 16871684 18488514) (.lf 19543670 21465870)) (.spT (.lf 16871684 18469465) (.lf 19543670 21446821))) (.lf 30428695 33345221))) (.spC (.spT (.spC (.spT (.lf 16795310 18433445) (.lf 19543633 21410795)) (.spT (.lf 16787133 18415865) (.lf 19534118 21391765))) (.lf 30399008 33278557)) (.spT (.spC (.spT (.lf 16787109 18395917) (.lf 19534090 21371813)) (.spT (.lf 16846994 18379794) (.lf 19515070 21352793))) (.lf 30384165 33214760))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16817042 18358536) (.lf 19524548 21332978)) (.spT (.lf 16838764 18323409) (.lf 19505536 21294956))) (.lf 30369322 33151128)) (.spT (.spC (.spT (.lf 16764318 18308118) (.lf 19507570 21279974)) (.spT (.lf 16764318 18289030) (.lf 19507570 21260887))) (.lf 30339664 33084494))) (.spC (.spT (.spC (.spT (.lf 16756148 18261214) (.lf 19498063 21231622)) (.spT (.lf 16756148 18232597) (.lf 19498063 21203005))) (.lf 30324879 33020850)) (.spT (.spC (.spT (.lf 16815842 18282074) (.lf 19478985 21173486)) (.spT (.lf 16815842 18262996) (.lf 19478985 21154407))) (.lf 30227683 32875057)))) (.spC (.spC (.spT (.spC (.spT (.lf 16807656 18247530) (.lf 19469502 21137534)) (.spT (.lf 16739793 18150965) (.lf 19479031 21118474))) (.lf 30198179 32808624)) (.spT (.spC (.spT (.lf 16807676 18208771) (.lf 19469525 21098779)) (.spT (.lf 16731623 18113668) (.lf 19469525 21079728))) (.lf 30231967 32745123))) (.spC (.spT (.spC (.spT (.lf 16798671 18161777) (.lf 19459095 21050236)) (.spT (.lf 16790469 18144184) (.lf 19449593 21031233))) (.lf 30183433 32696577)) (.spT (.spC (.spT (.lf 16790473 18124394) (.lf 19449598 21011443)) (.spT (.lf 16782275 18097313) (.lf 19440101 20982953))) (.lf 30168703 32633107)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p0 c4_B8_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p2 c4_B8_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p4 c4_B8_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p6 c4_B8_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p8 c4_B8_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p10 c4_B8_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p12 c4_B8_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B8_sub_101_p14 c4_B8_sub_101_p15))))

private theorem c4_B8_sub_102_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16783199 18080966) (.lf 19441172 20966765)) (.spT (.lf 16774988 18063355) (.lf 19431660 20947742))) (.lf 30187941 32567614)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16774212 18044489) (.lf 19430761 20928743)) (.spT (.lf 16774212 18025514) (.lf 19430761 20909768))) (.lf 30187941 32519158)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16774208 17998843) (.lf 19430756 20883096)) (.spT (.lf 16766021 17981284) (.lf 19421273 20864129))) (.lf 30173200 32419419)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16766021 17961301) (.lf 19421273 20844146)) (.spT (.lf 16766021 17942335) (.lf 19421273 20825180))) (.lf 30124768 32322555)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16757831 17926536) (.lf 19411786 20807973)) (.spT (.lf 16757831 17907579) (.lf 19411786 20789016))) (.lf 30110052 32271295)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16750403 17880326) (.lf 19403182 20760486)) (.spT (.lf 16750403 17861322) (.lf 19403182 20741482))) (.lf 30110052 32222887)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16742228 17843064) (.lf 19393712 20721818)) (.spT (.lf 16666472 17824069) (.lf 19393712 20702823))) (.lf 30095357 32159630)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16666472 17806775) (.lf 19393712 20685530)) (.spT (.lf 16666472 17787781) (.lf 19393712 20666535))) (.lf 30095357 32123341)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p8 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16672899 17776289) (.lf 19401192 20656153)) (.spT (.lf 16664778 17758791) (.lf 19391742 20637253))) (.lf 30095378 32074978)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p9 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16658349 17733227) (.lf 19384261 20610578)) (.spT (.lf 16658349 17714241) (.lf 19384261 20591593))) (.lf 30177413 32023831)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p10 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16656645 17704051) (.lf 19382278 20581108)) (.spT (.lf 16664762 17683758) (.lf 19391723 20562217))) (.lf 30177413 31975469)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p11 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16658349 17674476) (.lf 19384261 20551827)) (.spT (.lf 16658349 17645997) (.lf 19384261 20523349))) (.lf 30080690 31927108)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p12 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16658345 17638171) (.lf 19384257 20515522)) (.spT (.lf 16658345 17619186) (.lf 19384257 20496536))) (.lf 30080683 31890800)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p13 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16664738 17667056) (.lf 19391696 20469762)) (.spT (.lf 16664738 17591307) (.lf 19391696 20469762))) (.lf 30162678 31839678)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p14 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16664738 17573936) (.lf 19391696 20452391)) (.spT (.lf 16740487 17630803) (.lf 19391696 20433509))) (.lf 30162678 31803424)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_102_p15 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16650216 17605867) (.lf 19374796 20406130)) (.spT (.lf 16650216 17586890) (.lf 19374796 20387154))) (.lf 30066003 31658412)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_102 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16783199 18080966) (.lf 19441172 20966765)) (.spT (.lf 16774988 18063355) (.lf 19431660 20947742))) (.lf 30187941 32567614)) (.spT (.spC (.spT (.lf 16774212 18044489) (.lf 19430761 20928743)) (.spT (.lf 16774212 18025514) (.lf 19430761 20909768))) (.lf 30187941 32519158))) (.spC (.spT (.spC (.spT (.lf 16774208 17998843) (.lf 19430756 20883096)) (.spT (.lf 16766021 17981284) (.lf 19421273 20864129))) (.lf 30173200 32419419)) (.spT (.spC (.spT (.lf 16766021 17961301) (.lf 19421273 20844146)) (.spT (.lf 16766021 17942335) (.lf 19421273 20825180))) (.lf 30124768 32322555)))) (.spC (.spC (.spT (.spC (.spT (.lf 16757831 17926536) (.lf 19411786 20807973)) (.spT (.lf 16757831 17907579) (.lf 19411786 20789016))) (.lf 30110052 32271295)) (.spT (.spC (.spT (.lf 16750403 17880326) (.lf 19403182 20760486)) (.spT (.lf 16750403 17861322) (.lf 19403182 20741482))) (.lf 30110052 32222887))) (.spC (.spT (.spC (.spT (.lf 16742228 17843064) (.lf 19393712 20721818)) (.spT (.lf 16666472 17824069) (.lf 19393712 20702823))) (.lf 30095357 32159630)) (.spT (.spC (.spT (.lf 16666472 17806775) (.lf 19393712 20685530)) (.spT (.lf 16666472 17787781) (.lf 19393712 20666535))) (.lf 30095357 32123341))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16672899 17776289) (.lf 19401192 20656153)) (.spT (.lf 16664778 17758791) (.lf 19391742 20637253))) (.lf 30095378 32074978)) (.spT (.spC (.spT (.lf 16658349 17733227) (.lf 19384261 20610578)) (.spT (.lf 16658349 17714241) (.lf 19384261 20591593))) (.lf 30177413 32023831))) (.spC (.spT (.spC (.spT (.lf 16656645 17704051) (.lf 19382278 20581108)) (.spT (.lf 16664762 17683758) (.lf 19391723 20562217))) (.lf 30177413 31975469)) (.spT (.spC (.spT (.lf 16658349 17674476) (.lf 19384261 20551827)) (.spT (.lf 16658349 17645997) (.lf 19384261 20523349))) (.lf 30080690 31927108)))) (.spC (.spC (.spT (.spC (.spT (.lf 16658345 17638171) (.lf 19384257 20515522)) (.spT (.lf 16658345 17619186) (.lf 19384257 20496536))) (.lf 30080683 31890800)) (.spT (.spC (.spT (.lf 16664738 17667056) (.lf 19391696 20469762)) (.spT (.lf 16664738 17591307) (.lf 19391696 20469762))) (.lf 30162678 31839678))) (.spC (.spT (.spC (.spT (.lf 16664738 17573936) (.lf 19391696 20452391)) (.spT (.lf 16740487 17630803) (.lf 19391696 20433509))) (.lf 30162678 31803424)) (.spT (.spC (.spT (.lf 16650216 17605867) (.lf 19374796 20406130)) (.spT (.lf 16650216 17586890) (.lf 19374796 20387154))) (.lf 30066003 31658412)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p0 c4_B8_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p2 c4_B8_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p4 c4_B8_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p6 c4_B8_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p8 c4_B8_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p10 c4_B8_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p12 c4_B8_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B8_sub_102_p14 c4_B8_sub_102_p15))))

private theorem c4_B8_sub_103_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16650212 17571913) (.lf 19374792 20372175)) (.spT (.lf 16658365 17561053) (.lf 19384280 20362687))) (.lf 30065995 31624454)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16650212 17542551) (.lf 19374792 20342814)) (.spT (.lf 16666519 17539809) (.lf 19393768 20342814))) (.lf 30065995 31576117)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16664754 17510645) (.lf 19391714 20313354)) (.spT (.lf 16656637 17502565) (.lf 19382268 20303908))) (.lf 30080676 31542601)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16664754 17483837) (.lf 19391714 20286546)) (.spT (.lf 16732349 17466312) (.lf 19382268 20267655))) (.lf 30080676 31506348)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16740511 17456919) (.lf 19391723 20259629)) (.spT (.lf 16732357 17429948) (.lf 19382278 20231293))) (.lf 30177413 31469991)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16732357 17419369) (.lf 19382278 20220714)) (.spT (.lf 16672879 17416639) (.lf 19401169 20220714))) (.lf 30177413 31421630)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16740531 17391065) (.lf 19391746 20193778)) (.spT (.lf 16740531 17381615) (.lf 19391746 20184328))) (.lf 30192155 31400166)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16681024 17370945) (.lf 19410647 20176390)) (.spT (.lf 16681024 17352045) (.lf 19410647 20157490))) (.lf 30192155 31363878)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p8 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16681009 17334759) (.lf 19410628 20140201)) (.spT (.lf 16681009 17315858) (.lf 19410628 20121301))) (.lf 30143742 31279293)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p9 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16711753 17307540) (.lf 19402307 20111780)) (.spT (.lf 16682003 17296692) (.lf 19411786 20102301))) (.lf 30110052 31197313)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p10 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16712514 17319371) (.lf 19403191 20085841)) (.spT (.lf 16690949 17269225) (.lf 19422195 20076339))) (.lf 30110066 31160980)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p11 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16720679 17297994) (.lf 19412670 20065816)) (.spT (.lf 16758594 17278981) (.lf 19412670 20046803))) (.lf 30124775 31127352)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p12 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16728835 17269773) (.lf 19422140 20038945)) (.spT (.lf 16728835 17250750) (.lf 19422140 20019922))) (.lf 30139470 31105876)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p13 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16728835 17233431) (.lf 19422140 20002603)) (.spT (.lf 16745220 17230719) (.lf 19441162 20002603))) (.lf 30139470 31069534)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p14 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16743450 17210970) (.lf 19439108 19982562)) (.spT (.lf 16751606 17209620) (.lf 19448577 19982562))) (.lf 30154194 31035868)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_103_p15 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16743466 17193502) (.lf 19439126 19965097)) (.spT (.lf 16759785 17181328) (.lf 19458073 19955623))) (.lf 30168918 31014326)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_103 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16650212 17571913) (.lf 19374792 20372175)) (.spT (.lf 16658365 17561053) (.lf 19384280 20362687))) (.lf 30065995 31624454)) (.spT (.spC (.spT (.lf 16650212 17542551) (.lf 19374792 20342814)) (.spT (.lf 16666519 17539809) (.lf 19393768 20342814))) (.lf 30065995 31576117))) (.spC (.spT (.spC (.spT (.lf 16664754 17510645) (.lf 19391714 20313354)) (.spT (.lf 16656637 17502565) (.lf 19382268 20303908))) (.lf 30080676 31542601)) (.spT (.spC (.spT (.lf 16664754 17483837) (.lf 19391714 20286546)) (.spT (.lf 16732349 17466312) (.lf 19382268 20267655))) (.lf 30080676 31506348)))) (.spC (.spC (.spT (.spC (.spT (.lf 16740511 17456919) (.lf 19391723 20259629)) (.spT (.lf 16732357 17429948) (.lf 19382278 20231293))) (.lf 30177413 31469991)) (.spT (.spC (.spT (.lf 16732357 17419369) (.lf 19382278 20220714)) (.spT (.lf 16672879 17416639) (.lf 19401169 20220714))) (.lf 30177413 31421630))) (.spC (.spT (.spC (.spT (.lf 16740531 17391065) (.lf 19391746 20193778)) (.spT (.lf 16740531 17381615) (.lf 19391746 20184328))) (.lf 30192155 31400166)) (.spT (.spC (.spT (.lf 16681024 17370945) (.lf 19410647 20176390)) (.spT (.lf 16681024 17352045) (.lf 19410647 20157490))) (.lf 30192155 31363878))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16681009 17334759) (.lf 19410628 20140201)) (.spT (.lf 16681009 17315858) (.lf 19410628 20121301))) (.lf 30143742 31279293)) (.spT (.spC (.spT (.lf 16711753 17307540) (.lf 19402307 20111780)) (.spT (.lf 16682003 17296692) (.lf 19411786 20102301))) (.lf 30110052 31197313))) (.spC (.spT (.spC (.spT (.lf 16712514 17319371) (.lf 19403191 20085841)) (.spT (.lf 16690949 17269225) (.lf 19422195 20076339))) (.lf 30110066 31160980)) (.spT (.spC (.spT (.lf 16720679 17297994) (.lf 19412670 20065816)) (.spT (.lf 16758594 17278981) (.lf 19412670 20046803))) (.lf 30124775 31127352)))) (.spC (.spC (.spT (.spC (.spT (.lf 16728835 17269773) (.lf 19422140 20038945)) (.spT (.lf 16728835 17250750) (.lf 19422140 20019922))) (.lf 30139470 31105876)) (.spT (.spC (.spT (.lf 16728835 17233431) (.lf 19422140 20002603)) (.spT (.lf 16745220 17230719) (.lf 19441162 20002603))) (.lf 30139470 31069534))) (.spC (.spT (.spC (.spT (.lf 16743450 17210970) (.lf 19439108 19982562)) (.spT (.lf 16751606 17209620) (.lf 19448577 19982562))) (.lf 30154194 31035868)) (.spT (.spC (.spT (.lf 16743466 17193502) (.lf 19439126 19965097)) (.spT (.lf 16759785 17181328) (.lf 19458073 19955623))) (.lf 30168918 31014326)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p0 c4_B8_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p2 c4_B8_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p4 c4_B8_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p6 c4_B8_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p8 c4_B8_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p10 c4_B8_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p12 c4_B8_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B8_sub_103_p14 c4_B8_sub_103_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16947739 18736313) (.lf 19631770 21727090)) (.spT (.lf 16909396 18707499) (.lf 19631770 21698277))) (.lf 30434968 33695023)) (.spT (.spC (.spT (.lf 16922893 18692091) (.lf 19602989 21678484)) (.spT (.lf 16922893 18653691) (.lf 19602989 21640084))) (.lf 30517928 33630976))) (.spC (.spT (.spC (.spT (.lf 16921129 18644170) (.lf 19600946 21630252)) (.spT (.lf 16912891 18607453) (.lf 19591403 21592081))) (.lf 30488155 33551902)) (.spT (.spC (.spT (.lf 16904633 18588918) (.lf 19581837 21572088)) (.spT (.lf 16896399 18561756) (.lf 19572299 21543474))) (.lf 30473268 33487918)))) (.spC (.spC (.spT (.spC (.spT (.lf 16888128 18537042) (.lf 19562719 21517300)) (.spT (.lf 16888128 18517994) (.lf 19562719 21498252))) (.lf 30428695 33406176)) (.spT (.spC (.spT (.lf 16871684 18488514) (.lf 19543670 21465870)) (.spT (.lf 16871684 18469465) (.lf 19543670 21446821))) (.lf 30428695 33345221))) (.spC (.spT (.spC (.spT (.lf 16795310 18433445) (.lf 19543633 21410795)) (.spT (.lf 16787133 18415865) (.lf 19534118 21391765))) (.lf 30399008 33278557)) (.spT (.spC (.spT (.lf 16787109 18395917) (.lf 19534090 21371813)) (.spT (.lf 16846994 18379794) (.lf 19515070 21352793))) (.lf 30384165 33214760))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16817042 18358536) (.lf 19524548 21332978)) (.spT (.lf 16838764 18323409) (.lf 19505536 21294956))) (.lf 30369322 33151128)) (.spT (.spC (.spT (.lf 16764318 18308118) (.lf 19507570 21279974)) (.spT (.lf 16764318 18289030) (.lf 19507570 21260887))) (.lf 30339664 33084494))) (.spC (.spT (.spC (.spT (.lf 16756148 18261214) (.lf 19498063 21231622)) (.spT (.lf 16756148 18232597) (.lf 19498063 21203005))) (.lf 30324879 33020850)) (.spT (.spC (.spT (.lf 16815842 18282074) (.lf 19478985 21173486)) (.spT (.lf 16815842 18262996) (.lf 19478985 21154407))) (.lf 30227683 32875057)))) (.spC (.spC (.spT (.spC (.spT (.lf 16807656 18247530) (.lf 19469502 21137534)) (.spT (.lf 16739793 18150965) (.lf 19479031 21118474))) (.lf 30198179 32808624)) (.spT (.spC (.spT (.lf 16807676 18208771) (.lf 19469525 21098779)) (.spT (.lf 16731623 18113668) (.lf 19469525 21079728))) (.lf 30231967 32745123))) (.spC (.spT (.spC (.spT (.lf 16798671 18161777) (.lf 19459095 21050236)) (.spT (.lf 16790469 18144184) (.lf 19449593 21031233))) (.lf 30183433 32696577)) (.spT (.spC (.spT (.lf 16790473 18124394) (.lf 19449598 21011443)) (.spT (.lf 16782275 18097313) (.lf 19440101 20982953))) (.lf 30168703 32633107)))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16783199 18080966) (.lf 19441172 20966765)) (.spT (.lf 16774988 18063355) (.lf 19431660 20947742))) (.lf 30187941 32567614)) (.spT (.spC (.spT (.lf 16774212 18044489) (.lf 19430761 20928743)) (.spT (.lf 16774212 18025514) (.lf 19430761 20909768))) (.lf 30187941 32519158))) (.spC (.spT (.spC (.spT (.lf 16774208 17998843) (.lf 19430756 20883096)) (.spT (.lf 16766021 17981284) (.lf 19421273 20864129))) (.lf 30173200 32419419)) (.spT (.spC (.spT (.lf 16766021 17961301) (.lf 19421273 20844146)) (.spT (.lf 16766021 17942335) (.lf 19421273 20825180))) (.lf 30124768 32322555)))) (.spC (.spC (.spT (.spC (.spT (.lf 16757831 17926536) (.lf 19411786 20807973)) (.spT (.lf 16757831 17907579) (.lf 19411786 20789016))) (.lf 30110052 32271295)) (.spT (.spC (.spT (.lf 16750403 17880326) (.lf 19403182 20760486)) (.spT (.lf 16750403 17861322) (.lf 19403182 20741482))) (.lf 30110052 32222887))) (.spC (.spT (.spC (.spT (.lf 16742228 17843064) (.lf 19393712 20721818)) (.spT (.lf 16666472 17824069) (.lf 19393712 20702823))) (.lf 30095357 32159630)) (.spT (.spC (.spT (.lf 16666472 17806775) (.lf 19393712 20685530)) (.spT (.lf 16666472 17787781) (.lf 19393712 20666535))) (.lf 30095357 32123341))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16672899 17776289) (.lf 19401192 20656153)) (.spT (.lf 16664778 17758791) (.lf 19391742 20637253))) (.lf 30095378 32074978)) (.spT (.spC (.spT (.lf 16658349 17733227) (.lf 19384261 20610578)) (.spT (.lf 16658349 17714241) (.lf 19384261 20591593))) (.lf 30177413 32023831))) (.spC (.spT (.spC (.spT (.lf 16656645 17704051) (.lf 19382278 20581108)) (.spT (.lf 16664762 17683758) (.lf 19391723 20562217))) (.lf 30177413 31975469)) (.spT (.spC (.spT (.lf 16658349 17674476) (.lf 19384261 20551827)) (.spT (.lf 16658349 17645997) (.lf 19384261 20523349))) (.lf 30080690 31927108)))) (.spC (.spC (.spT (.spC (.spT (.lf 16658345 17638171) (.lf 19384257 20515522)) (.spT (.lf 16658345 17619186) (.lf 19384257 20496536))) (.lf 30080683 31890800)) (.spT (.spC (.spT (.lf 16664738 17667056) (.lf 19391696 20469762)) (.spT (.lf 16664738 17591307) (.lf 19391696 20469762))) (.lf 30162678 31839678))) (.spC (.spT (.spC (.spT (.lf 16664738 17573936) (.lf 19391696 20452391)) (.spT (.lf 16740487 17630803) (.lf 19391696 20433509))) (.lf 30162678 31803424)) (.spT (.spC (.spT (.lf 16650216 17605867) (.lf 19374796 20406130)) (.spT (.lf 16650216 17586890) (.lf 19374796 20387154))) (.lf 30066003 31658412)))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16650212 17571913) (.lf 19374792 20372175)) (.spT (.lf 16658365 17561053) (.lf 19384280 20362687))) (.lf 30065995 31624454)) (.spT (.spC (.spT (.lf 16650212 17542551) (.lf 19374792 20342814)) (.spT (.lf 16666519 17539809) (.lf 19393768 20342814))) (.lf 30065995 31576117))) (.spC (.spT (.spC (.spT (.lf 16664754 17510645) (.lf 19391714 20313354)) (.spT (.lf 16656637 17502565) (.lf 19382268 20303908))) (.lf 30080676 31542601)) (.spT (.spC (.spT (.lf 16664754 17483837) (.lf 19391714 20286546)) (.spT (.lf 16732349 17466312) (.lf 19382268 20267655))) (.lf 30080676 31506348)))) (.spC (.spC (.spT (.spC (.spT (.lf 16740511 17456919) (.lf 19391723 20259629)) (.spT (.lf 16732357 17429948) (.lf 19382278 20231293))) (.lf 30177413 31469991)) (.spT (.spC (.spT (.lf 16732357 17419369) (.lf 19382278 20220714)) (.spT (.lf 16672879 17416639) (.lf 19401169 20220714))) (.lf 30177413 31421630))) (.spC (.spT (.spC (.spT (.lf 16740531 17391065) (.lf 19391746 20193778)) (.spT (.lf 16740531 17381615) (.lf 19391746 20184328))) (.lf 30192155 31400166)) (.spT (.spC (.spT (.lf 16681024 17370945) (.lf 19410647 20176390)) (.spT (.lf 16681024 17352045) (.lf 19410647 20157490))) (.lf 30192155 31363878))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16681009 17334759) (.lf 19410628 20140201)) (.spT (.lf 16681009 17315858) (.lf 19410628 20121301))) (.lf 30143742 31279293)) (.spT (.spC (.spT (.lf 16711753 17307540) (.lf 19402307 20111780)) (.spT (.lf 16682003 17296692) (.lf 19411786 20102301))) (.lf 30110052 31197313))) (.spC (.spT (.spC (.spT (.lf 16712514 17319371) (.lf 19403191 20085841)) (.spT (.lf 16690949 17269225) (.lf 19422195 20076339))) (.lf 30110066 31160980)) (.spT (.spC (.spT (.lf 16720679 17297994) (.lf 19412670 20065816)) (.spT (.lf 16758594 17278981) (.lf 19412670 20046803))) (.lf 30124775 31127352)))) (.spC (.spC (.spT (.spC (.spT (.lf 16728835 17269773) (.lf 19422140 20038945)) (.spT (.lf 16728835 17250750) (.lf 19422140 20019922))) (.lf 30139470 31105876)) (.spT (.spC (.spT (.lf 16728835 17233431) (.lf 19422140 20002603)) (.spT (.lf 16745220 17230719) (.lf 19441162 20002603))) (.lf 30139470 31069534))) (.spC (.spT (.spC (.spT (.lf 16743450 17210970) (.lf 19439108 19982562)) (.spT (.lf 16751606 17209620) (.lf 19448577 19982562))) (.lf 30154194 31035868)) (.spT (.spC (.spT (.lf 16743466 17193502) (.lf 19439126 19965097)) (.spT (.lf 16759785 17181328) (.lf 19458073 19955623))) (.lf 30168918 31014326)))))) = true) :=
  ⟨c4_B8_sub_101, c4_B8_sub_102, c4_B8_sub_103⟩
