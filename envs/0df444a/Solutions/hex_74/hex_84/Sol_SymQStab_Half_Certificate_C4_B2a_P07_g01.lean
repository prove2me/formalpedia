-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:55.068767+00:00
-- url     : https://prove2.me/submissions/0a9aee87-e03c-4503-93c7-1b406d2c09be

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_138_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44353296 44353296) (.lf 48787637 51005834)) (.spT (.lf 44235516 44235516) (.lf 48692441 50863041))) (.spC (.spT (.lf 44119688 44119688) (.lf 48549880 50720433)) (.spT (.lf 44005784 44005784) (.lf 48455149 50578336)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43893774 43893774) (.lf 48360922 50436882)) (.spT (.lf 43783632 43783632) (.lf 48242969 50295338))) (.spC (.spT (.lf 43675330 43675330) (.lf 48125245 50154116)) (.spT (.lf 43568841 43568841) (.lf 48031343 50013261)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43464140 43464140) (.lf 47914951 49897732)) (.spT (.lf 43361203 43361203) (.lf 47821413 49757424))) (.spC (.spT (.lf 43260003 43260003) (.lf 47704718 49640593)) (.spT (.lf 43160519 43160519) (.lf 47611635 49500969)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43062726 43062726) (.lf 47519050 49361751)) (.spT (.lf 42966602 42966602) (.lf 47426329 49245851))) (.spC (.spT (.lf 42872124 42872124) (.lf 47333790 49130222)) (.spT (.lf 42779272 42779272) (.lf 47241432 49037863)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p4 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42688024 42688024) (.lf 47151011 48901010)) (.spT (.lf 42598360 42598360) (.lf 47059009 48786008))) (.spC (.spT (.lf 42510259 42510259) (.lf 46990209 48671319)) (.spT (.lf 42423703 42423703) (.lf 46921410 48579586)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p5 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42338671 42338671) (.lf 46829631 48442165)) (.spT (.lf 42255146 42255146) (.lf 46738256 48350790))) (.spC (.spT (.lf 42173110 42173110) (.lf 46647060 48259504)) (.spT (.lf 42092545 42092545) (.lf 46578796 48145730)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p6 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42013433 42013433) (.lf 46510657 48032123)) (.spT (.lf 41935758 41935758) (.lf 46419904 47941370))) (.spC (.spT (.lf 41859504 41859504) (.lf 46351840 47827974)) (.spT (.lf 41784654 41784654) (.lf 46284008 47737531)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_138_p7 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41711193 41711193) (.lf 46216462 47647308)) (.spT (.lf 41639106 41639106) (.lf 46148795 47534530))) (.spC (.spT (.lf 41568378 41568378) (.lf 46081326 47467149)) (.spT (.lf 41498994 41498994) (.lf 46013857 47354700)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_138 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44353296 44353296) (.lf 48787637 51005834)) (.spT (.lf 44235516 44235516) (.lf 48692441 50863041))) (.spC (.spT (.lf 44119688 44119688) (.lf 48549880 50720433)) (.spT (.lf 44005784 44005784) (.lf 48455149 50578336)))) (.spC (.spC (.spT (.lf 43893774 43893774) (.lf 48360922 50436882)) (.spT (.lf 43783632 43783632) (.lf 48242969 50295338))) (.spC (.spT (.lf 43675330 43675330) (.lf 48125245 50154116)) (.spT (.lf 43568841 43568841) (.lf 48031343 50013261))))) (.spC (.spC (.spC (.spT (.lf 43464140 43464140) (.lf 47914951 49897732)) (.spT (.lf 43361203 43361203) (.lf 47821413 49757424))) (.spC (.spT (.lf 43260003 43260003) (.lf 47704718 49640593)) (.spT (.lf 43160519 43160519) (.lf 47611635 49500969)))) (.spC (.spC (.spT (.lf 43062726 43062726) (.lf 47519050 49361751)) (.spT (.lf 42966602 42966602) (.lf 47426329 49245851))) (.spC (.spT (.lf 42872124 42872124) (.lf 47333790 49130222)) (.spT (.lf 42779272 42779272) (.lf 47241432 49037863)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42688024 42688024) (.lf 47151011 48901010)) (.spT (.lf 42598360 42598360) (.lf 47059009 48786008))) (.spC (.spT (.lf 42510259 42510259) (.lf 46990209 48671319)) (.spT (.lf 42423703 42423703) (.lf 46921410 48579586)))) (.spC (.spC (.spT (.lf 42338671 42338671) (.lf 46829631 48442165)) (.spT (.lf 42255146 42255146) (.lf 46738256 48350790))) (.spC (.spT (.lf 42173110 42173110) (.lf 46647060 48259504)) (.spT (.lf 42092545 42092545) (.lf 46578796 48145730))))) (.spC (.spC (.spC (.spT (.lf 42013433 42013433) (.lf 46510657 48032123)) (.spT (.lf 41935758 41935758) (.lf 46419904 47941370))) (.spC (.spT (.lf 41859504 41859504) (.lf 46351840 47827974)) (.spT (.lf 41784654 41784654) (.lf 46284008 47737531)))) (.spC (.spC (.spT (.lf 41711193 41711193) (.lf 46216462 47647308)) (.spT (.lf 41639106 41639106) (.lf 46148795 47534530))) (.spC (.spT (.lf 41568378 41568378) (.lf 46081326 47467149)) (.spT (.lf 41498994 41498994) (.lf 46013857 47354700))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B2a_sub_138_p0 c4_B2a_sub_138_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B2a_sub_138_p2 c4_B2a_sub_138_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B2a_sub_138_p4 c4_B2a_sub_138_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B2a_sub_138_p6 c4_B2a_sub_138_p7)))

private theorem c4_B2a_sub_139_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 74082814 74082814) (.lf 83327472 87244227)) (.spT (.lf 73695354 73695354) (.lf 82921788 86676269))) (.spC (.spT (.lf 73320666 73320666) (.lf 82517999 86191659)) (.spT (.lf 72958380 72958380) (.lf 82195977 85748879)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_139_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72608142 72608142) (.lf 81797173 85310911)) (.spT (.lf 72269617 72269617) (.lf 81478276 84832565))) (.spC (.spT (.lf 71942486 71942486) (.lf 81160619 84435494)) (.spT (.lf 71626446 71626446) (.lf 80844203 84000423)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_139_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71321210 71321210) (.lf 80532252 83646410)) (.spT (.lf 71026501 71026501) (.lf 80218286 83175462))) (.spC (.spT (.lf 70742061 70742061) (.lf 79905924 82862946)) (.spT (.lf 70467639 70467639) (.lf 79672053 82473161)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_139_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70203000 70203000) (.lf 79438476 82161928)) (.spT (.lf 69947920 69947920) (.lf 79206199 81774801))) (.spC (.spT (.lf 69702184 69702184) (.lf 78935889 81466004)) (.spT (.lf 69465590 69465590) (.lf 78743456 81158112)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_139 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 74082814 74082814) (.lf 83327472 87244227)) (.spT (.lf 73695354 73695354) (.lf 82921788 86676269))) (.spC (.spT (.lf 73320666 73320666) (.lf 82517999 86191659)) (.spT (.lf 72958380 72958380) (.lf 82195977 85748879)))) (.spC (.spC (.spT (.lf 72608142 72608142) (.lf 81797173 85310911)) (.spT (.lf 72269617 72269617) (.lf 81478276 84832565))) (.spC (.spT (.lf 71942486 71942486) (.lf 81160619 84435494)) (.spT (.lf 71626446 71626446) (.lf 80844203 84000423))))) (.spC (.spC (.spC (.spT (.lf 71321210 71321210) (.lf 80532252 83646410)) (.spT (.lf 71026501 71026501) (.lf 80218286 83175462))) (.spC (.spT (.lf 70742061 70742061) (.lf 79905924 82862946)) (.spT (.lf 70467639 70467639) (.lf 79672053 82473161)))) (.spC (.spC (.spT (.lf 70203000 70203000) (.lf 79438476 82161928)) (.spT (.lf 69947920 69947920) (.lf 79206199 81774801))) (.spC (.spT (.lf 69702184 69702184) (.lf 78935889 81466004)) (.spT (.lf 69465590 69465590) (.lf 78743456 81158112)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B2a_sub_139_p0 c4_B2a_sub_139_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B2a_sub_139_p2 c4_B2a_sub_139_p3))

private theorem c4_B2a_sub_140_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 128586919 135011961) (.lf 128586919 135011961)) (.lf 180843836 180843836)) (.spT (.spC (.lf 127463343 133456905) (.lf 127463343 133456905)) (.lf 179009469 179009469))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_140_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 126638634 132206352) (.lf 126638634 132206352)) (.lf 177294808 177294808)) (.spT (.spC (.lf 125653119 130794914) (.lf 125653119 130794914)) (.lf 175693280 175693280))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_140_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 124513959 129804532) (.lf 124513959 129804532)) (.lf 174198943 174198943)) (.spT (.spC (.lf 123828699 128553017) (.lf 123828699 128553017)) (.lf 172806421 172806421))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_140_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 123107823 127410517) (.lf 123107823 127410517)) (.lf 171510847 171510847)) (.spT (.spC (.lf 122388595 126414069) (.lf 122388595 126414069)) (.lf 170307818 170307818))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_140 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 128586919 135011961) (.lf 128586919 135011961)) (.lf 180843836 180843836)) (.spT (.spC (.lf 127463343 133456905) (.lf 127463343 133456905)) (.lf 179009469 179009469))) (.spC (.spT (.spC (.lf 126638634 132206352) (.lf 126638634 132206352)) (.lf 177294808 177294808)) (.spT (.spC (.lf 125653119 130794914) (.lf 125653119 130794914)) (.lf 175693280 175693280)))) (.spC (.spC (.spT (.spC (.lf 124513959 129804532) (.lf 124513959 129804532)) (.lf 174198943 174198943)) (.spT (.spC (.lf 123828699 128553017) (.lf 123828699 128553017)) (.lf 172806421 172806421))) (.spC (.spT (.spC (.lf 123107823 127410517) (.lf 123107823 127410517)) (.lf 171510847 171510847)) (.spT (.spC (.lf 122388595 126414069) (.lf 122388595 126414069)) (.lf 170307818 170307818))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B2a_sub_140_p0 c4_B2a_sub_140_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B2a_sub_140_p2 c4_B2a_sub_140_p3))

private theorem c4_B2a_sub_141_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 228380002 228380002) (.lf 242611610 255957141)) (.spT (.lf 226063458 226063458) (.lf 240489643 252892077))) (.lf 345429853 345429853)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_141_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 223898085 223898085) (.lf 238385952 250341953)) (.spT (.lf 221875583 221875583) (.lf 236296884 247556528))) (.lf 338842397 338842397)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_141_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 219988449 219988449) (.lf 234707647 245281036)) (.spT (.lf 218229891 218229891) (.lf 233107887 242995664))) (.lf 333101560 333101560)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_141_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 216593766 216593766) (.lf 231742000 240903787)) (.spT (.lf 215074511 215074511) (.lf 230386783 238870962))) (.lf 328124440 328124440)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_141 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 228380002 228380002) (.lf 242611610 255957141)) (.spT (.lf 226063458 226063458) (.lf 240489643 252892077))) (.lf 345429853 345429853)) (.spT (.spC (.spT (.lf 223898085 223898085) (.lf 238385952 250341953)) (.spT (.lf 221875583 221875583) (.lf 236296884 247556528))) (.lf 338842397 338842397))) (.spC (.spT (.spC (.spT (.lf 219988449 219988449) (.lf 234707647 245281036)) (.spT (.lf 218229891 218229891) (.lf 233107887 242995664))) (.lf 333101560 333101560)) (.spT (.spC (.spT (.lf 216593766 216593766) (.lf 231742000 240903787)) (.spT (.lf 215074511 215074511) (.lf 230386783 238870962))) (.lf 328124440 328124440)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B2a_sub_141_p0 c4_B2a_sub_141_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B2a_sub_141_p2 c4_B2a_sub_141_p3))

private theorem c4_B2a_sub_142_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 419368790 445866511) (.lf 463751233 493872010)) (.spT (.lf 412879525 436737040) (.lf 456575198 483107958))) (.lf 632292086 677365717)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_142_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 408168446 428275738) (.lf 450392768 474018753)) (.spT (.lf 402197408 420167740) (.lf 444282789 465290211))) (.lf 615268837 649620779)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_142 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 419368790 445866511) (.lf 463751233 493872010)) (.spT (.lf 412879525 436737040) (.lf 456575198 483107958))) (.lf 632292086 677365717)) (.spT (.spC (.spT (.lf 408168446 428275738) (.lf 450392768 474018753)) (.spT (.lf 402197408 420167740) (.lf 444282789 465290211))) (.lf 615268837 649620779))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B2a_sub_142_p0 c4_B2a_sub_142_p1)

theorem c4_B2a_sub_143 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 799674668 863899543) (.lf 882399634 958688566)) (.spT (.lf 778144966 827402455) (.lf 858642721 917962429))) (.spC (.lf 1182566347 1292919425) (.lf 1171017847 1267512726))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_144 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1479540730 1638659327) (.lf 1479540730 1638659327)) (.lf 1757744969 1967446156)) (.spT (.spC (.lf 2010025632 2283084386) (.lf 2010025632 2283084386)) (.spC (.spT (.lf 2259367797 2642934550) (.lf 2315990901 2718432022)) (.lf 2242590581 2580019990)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 44353296 44353296) (.lf 48787637 51005834)) (.spT (.lf 44235516 44235516) (.lf 48692441 50863041))) (.spC (.spT (.lf 44119688 44119688) (.lf 48549880 50720433)) (.spT (.lf 44005784 44005784) (.lf 48455149 50578336)))) (.spC (.spC (.spT (.lf 43893774 43893774) (.lf 48360922 50436882)) (.spT (.lf 43783632 43783632) (.lf 48242969 50295338))) (.spC (.spT (.lf 43675330 43675330) (.lf 48125245 50154116)) (.spT (.lf 43568841 43568841) (.lf 48031343 50013261))))) (.spC (.spC (.spC (.spT (.lf 43464140 43464140) (.lf 47914951 49897732)) (.spT (.lf 43361203 43361203) (.lf 47821413 49757424))) (.spC (.spT (.lf 43260003 43260003) (.lf 47704718 49640593)) (.spT (.lf 43160519 43160519) (.lf 47611635 49500969)))) (.spC (.spC (.spT (.lf 43062726 43062726) (.lf 47519050 49361751)) (.spT (.lf 42966602 42966602) (.lf 47426329 49245851))) (.spC (.spT (.lf 42872124 42872124) (.lf 47333790 49130222)) (.spT (.lf 42779272 42779272) (.lf 47241432 49037863)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42688024 42688024) (.lf 47151011 48901010)) (.spT (.lf 42598360 42598360) (.lf 47059009 48786008))) (.spC (.spT (.lf 42510259 42510259) (.lf 46990209 48671319)) (.spT (.lf 42423703 42423703) (.lf 46921410 48579586)))) (.spC (.spC (.spT (.lf 42338671 42338671) (.lf 46829631 48442165)) (.spT (.lf 42255146 42255146) (.lf 46738256 48350790))) (.spC (.spT (.lf 42173110 42173110) (.lf 46647060 48259504)) (.spT (.lf 42092545 42092545) (.lf 46578796 48145730))))) (.spC (.spC (.spC (.spT (.lf 42013433 42013433) (.lf 46510657 48032123)) (.spT (.lf 41935758 41935758) (.lf 46419904 47941370))) (.spC (.spT (.lf 41859504 41859504) (.lf 46351840 47827974)) (.spT (.lf 41784654 41784654) (.lf 46284008 47737531)))) (.spC (.spC (.spT (.lf 41711193 41711193) (.lf 46216462 47647308)) (.spT (.lf 41639106 41639106) (.lf 46148795 47534530))) (.spC (.spT (.lf 41568378 41568378) (.lf 46081326 47467149)) (.spT (.lf 41498994 41498994) (.lf 46013857 47354700))))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 74082814 74082814) (.lf 83327472 87244227)) (.spT (.lf 73695354 73695354) (.lf 82921788 86676269))) (.spC (.spT (.lf 73320666 73320666) (.lf 82517999 86191659)) (.spT (.lf 72958380 72958380) (.lf 82195977 85748879)))) (.spC (.spC (.spT (.lf 72608142 72608142) (.lf 81797173 85310911)) (.spT (.lf 72269617 72269617) (.lf 81478276 84832565))) (.spC (.spT (.lf 71942486 71942486) (.lf 81160619 84435494)) (.spT (.lf 71626446 71626446) (.lf 80844203 84000423))))) (.spC (.spC (.spC (.spT (.lf 71321210 71321210) (.lf 80532252 83646410)) (.spT (.lf 71026501 71026501) (.lf 80218286 83175462))) (.spC (.spT (.lf 70742061 70742061) (.lf 79905924 82862946)) (.spT (.lf 70467639 70467639) (.lf 79672053 82473161)))) (.spC (.spC (.spT (.lf 70203000 70203000) (.lf 79438476 82161928)) (.spT (.lf 69947920 69947920) (.lf 79206199 81774801))) (.spC (.spT (.lf 69702184 69702184) (.lf 78935889 81466004)) (.spT (.lf 69465590 69465590) (.lf 78743456 81158112)))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 128586919 135011961) (.lf 128586919 135011961)) (.lf 180843836 180843836)) (.spT (.spC (.lf 127463343 133456905) (.lf 127463343 133456905)) (.lf 179009469 179009469))) (.spC (.spT (.spC (.lf 126638634 132206352) (.lf 126638634 132206352)) (.lf 177294808 177294808)) (.spT (.spC (.lf 125653119 130794914) (.lf 125653119 130794914)) (.lf 175693280 175693280)))) (.spC (.spC (.spT (.spC (.lf 124513959 129804532) (.lf 124513959 129804532)) (.lf 174198943 174198943)) (.spT (.spC (.lf 123828699 128553017) (.lf 123828699 128553017)) (.lf 172806421 172806421))) (.spC (.spT (.spC (.lf 123107823 127410517) (.lf 123107823 127410517)) (.lf 171510847 171510847)) (.spT (.spC (.lf 122388595 126414069) (.lf 122388595 126414069)) (.lf 170307818 170307818))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 228380002 228380002) (.lf 242611610 255957141)) (.spT (.lf 226063458 226063458) (.lf 240489643 252892077))) (.lf 345429853 345429853)) (.spT (.spC (.spT (.lf 223898085 223898085) (.lf 238385952 250341953)) (.spT (.lf 221875583 221875583) (.lf 236296884 247556528))) (.lf 338842397 338842397))) (.spC (.spT (.spC (.spT (.lf 219988449 219988449) (.lf 234707647 245281036)) (.spT (.lf 218229891 218229891) (.lf 233107887 242995664))) (.lf 333101560 333101560)) (.spT (.spC (.spT (.lf 216593766 216593766) (.lf 231742000 240903787)) (.spT (.lf 215074511 215074511) (.lf 230386783 238870962))) (.lf 328124440 328124440)))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 419368790 445866511) (.lf 463751233 493872010)) (.spT (.lf 412879525 436737040) (.lf 456575198 483107958))) (.lf 632292086 677365717)) (.spT (.spC (.spT (.lf 408168446 428275738) (.lf 450392768 474018753)) (.spT (.lf 402197408 420167740) (.lf 444282789 465290211))) (.lf 615268837 649620779))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 799674668 863899543) (.lf 882399634 958688566)) (.spT (.lf 778144966 827402455) (.lf 858642721 917962429))) (.spC (.lf 1182566347 1292919425) (.lf 1171017847 1267512726))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1479540730 1638659327) (.lf 1479540730 1638659327)) (.lf 1757744969 1967446156)) (.spT (.spC (.lf 2010025632 2283084386) (.lf 2010025632 2283084386)) (.spC (.spT (.lf 2259367797 2642934550) (.lf 2315990901 2718432022)) (.lf 2242590581 2580019990)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B2a_sub_138, c4_B2a_sub_139, c4_B2a_sub_140, c4_B2a_sub_141, c4_B2a_sub_142, c4_B2a_sub_143, c4_B2a_sub_144, c4_B2a_bot_s2_1⟩
