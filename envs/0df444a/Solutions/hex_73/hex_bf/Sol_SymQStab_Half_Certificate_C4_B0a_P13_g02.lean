-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P13_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:15:20.619494+00:00
-- url     : https://prove2.me/submissions/b02316bf-d5bb-4d94-b6bd-92cbf8b2101d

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_204_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42464224 42464224) (.lf 53887419 53887419)) (.spT (.lf 42351460 42351460) (.lf 53744321 53744321))) (.spC (.spT (.lf 42240566 42240566) (.lf 53603595 53603595)) (.spT (.lf 42131513 42131513) (.lf 53465206 53465206)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42024274 42024274) (.lf 53329119 53329119)) (.spT (.lf 41918823 41918823) (.lf 53195301 53195301))) (.spC (.spT (.lf 41815133 41815133) (.lf 53063718 53063718)) (.spT (.lf 41713180 41713180) (.lf 52934338 52934338)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41612939 41612939) (.lf 52807131 52807131)) (.spT (.lf 41514385 41514385) (.lf 52682066 52682066))) (.spC (.spT (.lf 41417496 41417496) (.lf 52559114 52559114)) (.spT (.lf 41322249 41322249) (.lf 52438244 52438244)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41228621 41228621) (.lf 52319430 52319430)) (.spT (.lf 41136591 41136591) (.lf 52202643 52202643))) (.spC (.spT (.lf 41046138 41046138) (.lf 52087857 52087857)) (.spT (.lf 40957240 40957240) (.lf 51975045 51975045)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40869878 40869878) (.lf 51864182 51864182)) (.spT (.lf 40784033 40784033) (.lf 51755244 51755244))) (.spC (.spT (.lf 40699685 40699685) (.lf 51648205 51648205)) (.spT (.lf 40616815 40616815) (.lf 51543043 51543043)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40535405 40535405) (.lf 51439733 51439733)) (.spT (.lf 40455438 40455438) (.lf 51338254 51338254))) (.spC (.spT (.lf 40376895 40376895) (.lf 51238583 51238583)) (.spT (.lf 40299761 40299761) (.lf 51140700 51140700)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40224019 40224019) (.lf 51044582 51044582)) (.spT (.lf 40149653 40149653) (.lf 50950211 50950211))) (.spC (.spT (.lf 40076646 40076646) (.lf 50857565 50857565)) (.spT (.lf 40004984 40004984) (.lf 50766625 50766625)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_204_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39934652 39934652) (.lf 50677373 50677373)) (.spT (.lf 39865635 39865635) (.lf 50589791 50589791))) (.spC (.spT (.lf 39797920 39797920) (.lf 50503859 50503859)) (.spT (.lf 39731491 39731491) (.lf 50419560 50419560)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_204 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42464224 42464224) (.lf 53887419 53887419)) (.spT (.lf 42351460 42351460) (.lf 53744321 53744321))) (.spC (.spT (.lf 42240566 42240566) (.lf 53603595 53603595)) (.spT (.lf 42131513 42131513) (.lf 53465206 53465206)))) (.spC (.spC (.spT (.lf 42024274 42024274) (.lf 53329119 53329119)) (.spT (.lf 41918823 41918823) (.lf 53195301 53195301))) (.spC (.spT (.lf 41815133 41815133) (.lf 53063718 53063718)) (.spT (.lf 41713180 41713180) (.lf 52934338 52934338))))) (.spC (.spC (.spC (.spT (.lf 41612939 41612939) (.lf 52807131 52807131)) (.spT (.lf 41514385 41514385) (.lf 52682066 52682066))) (.spC (.spT (.lf 41417496 41417496) (.lf 52559114 52559114)) (.spT (.lf 41322249 41322249) (.lf 52438244 52438244)))) (.spC (.spC (.spT (.lf 41228621 41228621) (.lf 52319430 52319430)) (.spT (.lf 41136591 41136591) (.lf 52202643 52202643))) (.spC (.spT (.lf 41046138 41046138) (.lf 52087857 52087857)) (.spT (.lf 40957240 40957240) (.lf 51975045 51975045)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40869878 40869878) (.lf 51864182 51864182)) (.spT (.lf 40784033 40784033) (.lf 51755244 51755244))) (.spC (.spT (.lf 40699685 40699685) (.lf 51648205 51648205)) (.spT (.lf 40616815 40616815) (.lf 51543043 51543043)))) (.spC (.spC (.spT (.lf 40535405 40535405) (.lf 51439733 51439733)) (.spT (.lf 40455438 40455438) (.lf 51338254 51338254))) (.spC (.spT (.lf 40376895 40376895) (.lf 51238583 51238583)) (.spT (.lf 40299761 40299761) (.lf 51140700 51140700))))) (.spC (.spC (.spC (.spT (.lf 40224019 40224019) (.lf 51044582 51044582)) (.spT (.lf 40149653 40149653) (.lf 50950211 50950211))) (.spC (.spT (.lf 40076646 40076646) (.lf 50857565 50857565)) (.spT (.lf 40004984 40004984) (.lf 50766625 50766625)))) (.spC (.spC (.spT (.lf 39934652 39934652) (.lf 50677373 50677373)) (.spT (.lf 39865635 39865635) (.lf 50589791 50589791))) (.spC (.spT (.lf 39797920 39797920) (.lf 50503859 50503859)) (.spT (.lf 39731491 39731491) (.lf 50419560 50419560))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0a_sub_204_p0 c4_B0a_sub_204_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0a_sub_204_p2 c4_B0a_sub_204_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0a_sub_204_p4 c4_B0a_sub_204_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0a_sub_204_p6 c4_B0a_sub_204_p7)))

private theorem c4_B0a_sub_205_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65310614 65310614) (.lf 70781286 71246098)) (.spT (.lf 65137182 65137182) (.lf 70574323 71039136))) (.lf 93743447 93743447)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64966624 64966624) (.lf 70378749 70867498)) (.spT (.lf 64798899 64798899) (.lf 70241291 70695675))) (.lf 93253160 93253160)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64633964 64633964) (.lf 70023832 70489581)) (.spT (.lf 64471778 64471778) (.lf 69887200 70352949))) (.lf 92779035 92779035)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64312302 64312302) (.lf 69716776 70172010)) (.spT (.lf 64155497 64155497) (.lf 69546901 69968159))) (.lf 92320602 92320602)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64001324 64001324) (.lf 69346464 69800474)) (.spT (.lf 63849747 63849747) (.lf 69211154 69631336))) (.lf 91877415 91877415)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63700731 63700731) (.lf 69042510 69445812)) (.spT (.lf 63554239 63554239) (.lf 68907859 69311161))) (.lf 91449050 91449050)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63410238 63410238) (.lf 68739411 69126911)) (.spT (.lf 63268694 63268694) (.lf 68605416 68992916))) (.lf 91035103 91035103)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63129576 63129576) (.lf 68438053 68836752)) (.spT (.lf 62992850 62992850) (.lf 68304580 68669912))) (.lf 90635191 90635191)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62858486 62858486) (.lf 68141052 68528376)) (.spT (.lf 62726455 62726455) (.lf 68008094 68362179))) (.lf 90248948 90248948)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62596726 62596726) (.lf 67875427 68219340)) (.spT (.lf 62469270 62469270) (.lf 67743052 68086965))) (.lf 89876028 89876028)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62344061 62344061) (.lf 67610804 67971033)) (.spT (.lf 62221070 62221070) (.lf 67478945 67806209))) (.lf 89516100 89516100)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62100271 62100271) (.lf 67347214 67674864)) (.spT (.lf 61981638 61981638) (.lf 67215869 67543519))) (.lf 89168851 89168851)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p12 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61865145 61865145) (.lf 67084797 67429626)) (.spT (.lf 61750769 61750769) (.lf 66986624 67298729))) (.lf 88833980 88833980)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p13 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61638483 61638483) (.lf 66855950 67168314)) (.spT (.lf 61528266 61528266) (.lf 66725500 67037864))) (.lf 88511205 88511205)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p14 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61420095 61420095) (.lf 66627772 66902734)) (.spT (.lf 61313946 61313946) (.lf 66530268 66805230))) (.lf 88200254 88200254)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_205_p15 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61209798 61209798) (.lf 66400484 66708094)) (.spT (.lf 61107629 61107629) (.lf 66303312 66578532))) (.lf 87900870 87900870)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_205 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 65310614 65310614) (.lf 70781286 71246098)) (.spT (.lf 65137182 65137182) (.lf 70574323 71039136))) (.lf 93743447 93743447)) (.spT (.spC (.spT (.lf 64966624 64966624) (.lf 70378749 70867498)) (.spT (.lf 64798899 64798899) (.lf 70241291 70695675))) (.lf 93253160 93253160))) (.spC (.spT (.spC (.spT (.lf 64633964 64633964) (.lf 70023832 70489581)) (.spT (.lf 64471778 64471778) (.lf 69887200 70352949))) (.lf 92779035 92779035)) (.spT (.spC (.spT (.lf 64312302 64312302) (.lf 69716776 70172010)) (.spT (.lf 64155497 64155497) (.lf 69546901 69968159))) (.lf 92320602 92320602)))) (.spC (.spC (.spT (.spC (.spT (.lf 64001324 64001324) (.lf 69346464 69800474)) (.spT (.lf 63849747 63849747) (.lf 69211154 69631336))) (.lf 91877415 91877415)) (.spT (.spC (.spT (.lf 63700731 63700731) (.lf 69042510 69445812)) (.spT (.lf 63554239 63554239) (.lf 68907859 69311161))) (.lf 91449050 91449050))) (.spC (.spT (.spC (.spT (.lf 63410238 63410238) (.lf 68739411 69126911)) (.spT (.lf 63268694 63268694) (.lf 68605416 68992916))) (.lf 91035103 91035103)) (.spT (.spC (.spT (.lf 63129576 63129576) (.lf 68438053 68836752)) (.spT (.lf 62992850 62992850) (.lf 68304580 68669912))) (.lf 90635191 90635191))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62858486 62858486) (.lf 68141052 68528376)) (.spT (.lf 62726455 62726455) (.lf 68008094 68362179))) (.lf 90248948 90248948)) (.spT (.spC (.spT (.lf 62596726 62596726) (.lf 67875427 68219340)) (.spT (.lf 62469270 62469270) (.lf 67743052 68086965))) (.lf 89876028 89876028))) (.spC (.spT (.spC (.spT (.lf 62344061 62344061) (.lf 67610804 67971033)) (.spT (.lf 62221070 62221070) (.lf 67478945 67806209))) (.lf 89516100 89516100)) (.spT (.spC (.spT (.lf 62100271 62100271) (.lf 67347214 67674864)) (.spT (.lf 61981638 61981638) (.lf 67215869 67543519))) (.lf 89168851 89168851)))) (.spC (.spC (.spT (.spC (.spT (.lf 61865145 61865145) (.lf 67084797 67429626)) (.spT (.lf 61750769 61750769) (.lf 66986624 67298729))) (.lf 88833980 88833980)) (.spT (.spC (.spT (.lf 61638483 61638483) (.lf 66855950 67168314)) (.spT (.lf 61528266 61528266) (.lf 66725500 67037864))) (.lf 88511205 88511205))) (.spC (.spT (.spC (.spT (.lf 61420095 61420095) (.lf 66627772 66902734)) (.spT (.lf 61313946 61313946) (.lf 66530268 66805230))) (.lf 88200254 88200254)) (.spT (.spC (.spT (.lf 61209798 61209798) (.lf 66400484 66708094)) (.spT (.lf 61107629 61107629) (.lf 66303312 66578532))) (.lf 87900870 87900870)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p0 c4_B0a_sub_205_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p2 c4_B0a_sub_205_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p4 c4_B0a_sub_205_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p6 c4_B0a_sub_205_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p8 c4_B0a_sub_205_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p10 c4_B0a_sub_205_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p12 c4_B0a_sub_205_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) c4_B0a_sub_205_p14 c4_B0a_sub_205_p15))))

private theorem c4_B0a_sub_206_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116559376 116559376) (.lf 127317293 128524434)) (.spT (.lf 115949759 115949759) (.lf 126698045 127843262))) (.spC (.lf 171823212 173968928) (.lf 171823212 173968928))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115360238 115360238) (.lf 126045677 127213406)) (.spT (.lf 114790229 114790229) (.lf 125307128 126536403))) (.spC (.lf 169988207 172127681) (.lf 169988207 172127681))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114239176 114239176) (.lf 124780740 125910754)) (.spT (.lf 113706553 113706553) (.lf 124294265 125302660))) (.spC (.lf 168626641 170615535) (.lf 168626641 170615535))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113191856 113191856) (.lf 123763727 124796754)) (.spT (.lf 112694611 112694611) (.lf 123162348 124135237))) (.spC (.lf 167432685 168990048) (.lf 167432685 168990048))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112214362 112214362) (.lf 122686070 123654142)) (.spT (.lf 111750678 111750678) (.lf 122208693 123057420))) (.lf 165573068 167343002)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111303148 111303148) (.lf 121672107 122571913)) (.spT (.lf 110871383 110871383) (.lf 121257652 122098251))) (.spC (.lf 164843352 165979990) (.lf 164843352 165979990))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110455009 110455009) (.lf 120785261 121617758)) (.spT (.lf 110053675 110053675) (.lf 120373828 121206324))) (.lf 163641839 164709441)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_206_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109667042 109667042) (.lf 119962394 120727388)) (.spT (.lf 109294792 109294792) (.lf 119553763 120318757))) (.lf 163054157 163054157)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_206 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 116559376 116559376) (.lf 127317293 128524434)) (.spT (.lf 115949759 115949759) (.lf 126698045 127843262))) (.spC (.lf 171823212 173968928) (.lf 171823212 173968928))) (.spT (.spC (.spT (.lf 115360238 115360238) (.lf 126045677 127213406)) (.spT (.lf 114790229 114790229) (.lf 125307128 126536403))) (.spC (.lf 169988207 172127681) (.lf 169988207 172127681)))) (.spC (.spT (.spC (.spT (.lf 114239176 114239176) (.lf 124780740 125910754)) (.spT (.lf 113706553 113706553) (.lf 124294265 125302660))) (.spC (.lf 168626641 170615535) (.lf 168626641 170615535))) (.spT (.spC (.spT (.lf 113191856 113191856) (.lf 123763727 124796754)) (.spT (.lf 112694611 112694611) (.lf 123162348 124135237))) (.spC (.lf 167432685 168990048) (.lf 167432685 168990048))))) (.spC (.spC (.spT (.spC (.spT (.lf 112214362 112214362) (.lf 122686070 123654142)) (.spT (.lf 111750678 111750678) (.lf 122208693 123057420))) (.lf 165573068 167343002)) (.spT (.spC (.spT (.lf 111303148 111303148) (.lf 121672107 122571913)) (.spT (.lf 110871383 110871383) (.lf 121257652 122098251))) (.spC (.lf 164843352 165979990) (.lf 164843352 165979990)))) (.spC (.spT (.spC (.spT (.lf 110455009 110455009) (.lf 120785261 121617758)) (.spT (.lf 110053675 110053675) (.lf 120373828 121206324))) (.lf 163641839 164709441)) (.spT (.spC (.spT (.lf 109667042 109667042) (.lf 119962394 120727388)) (.spT (.lf 109294792 109294792) (.lf 119553763 120318757))) (.lf 163054157 163054157))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0a_sub_206_p0 c4_B0a_sub_206_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0a_sub_206_p2 c4_B0a_sub_206_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0a_sub_206_p4 c4_B0a_sub_206_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0a_sub_206_p6 c4_B0a_sub_206_p7)))

private theorem c4_B0a_sub_207_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 218652961 218652961) (.lf 264164491 264164491)) (.spT (.lf 216435082 216435082) (.lf 261484972 261484972))) (.spC (.spT (.lf 309676021 309676021) (.lf 328116999 335009178)) (.spT (.lf 306534862 306534862) (.lf 325244379 331498199)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_207_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 214361936 214361936) (.lf 258980310 258980310)) (.spT (.lf 212425576 212425576) (.lf 256640906 256640906))) (.spC (.lf 320518416 326204123) (.spT (.lf 300856237 300856237) (.lf 319579398 324952098)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_207_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 210618817 210618817) (.lf 254458080 254458080)) (.spT (.lf 208935159 208935159) (.lf 252423977 252423977))) (.spC (.lf 315571044 320430134) (.spT (.lf 295912795 295912795) (.lf 314646519 319505610)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_207_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207368719 207368719) (.lf 250531490 250531490)) (.spT (.lf 205914171 205914171) (.lf 248774185 248774185))) (.spC (.lf 311132848 315447504) (.spT (.lf 291634200 291634200) (.lf 310525166 314535982)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_207 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 218652961 218652961) (.lf 264164491 264164491)) (.spT (.lf 216435082 216435082) (.lf 261484972 261484972))) (.spC (.spT (.lf 309676021 309676021) (.lf 328116999 335009178)) (.spT (.lf 306534862 306534862) (.lf 325244379 331498199)))) (.spT (.spC (.spT (.lf 214361936 214361936) (.lf 258980310 258980310)) (.spT (.lf 212425576 212425576) (.lf 256640906 256640906))) (.spC (.lf 320518416 326204123) (.spT (.lf 300856237 300856237) (.lf 319579398 324952098))))) (.spC (.spT (.spC (.spT (.lf 210618817 210618817) (.lf 254458080 254458080)) (.spT (.lf 208935159 208935159) (.lf 252423977 252423977))) (.spC (.lf 315571044 320430134) (.spT (.lf 295912795 295912795) (.lf 314646519 319505610)))) (.spT (.spC (.spT (.lf 207368719 207368719) (.lf 250531490 250531490)) (.spT (.lf 205914171 205914171) (.lf 248774185 248774185))) (.spC (.lf 311132848 315447504) (.spT (.lf 291634200 291634200) (.lf 310525166 314535982)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B0a_sub_207_p0 c4_B0a_sub_207_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B0a_sub_207_p2 c4_B0a_sub_207_p3))

private theorem c4_B0a_sub_208_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 414537787 425321793) (.lf 502280126 516645452)) (.spT (.lf 407349270 416839447) (.lf 493570066 506579459))) (.spC (.spT (.lf 588440608 608672423) (.lf 631617592 654316663)) (.spT (.lf 579409114 596028331) (.lf 620622314 640877990)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_208_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 401739703 408979938) (.lf 485724080 497293407)) (.spT (.lf 395403870 402237356) (.lf 478242262 488491764))) (.spC (.spT (.lf 568887365 585183070) (.lf 611912460 629403306)) (.spT (.lf 562333812 575090506) (.lf 603595203 618709690)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_208 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 414537787 425321793) (.lf 502280126 516645452)) (.spT (.lf 407349270 416839447) (.lf 493570066 506579459))) (.spC (.spT (.lf 588440608 608672423) (.lf 631617592 654316663)) (.spT (.lf 579409114 596028331) (.lf 620622314 640877990)))) (.spT (.spC (.spT (.lf 401739703 408979938) (.lf 485724080 497293407)) (.spT (.lf 395403870 402237356) (.lf 478242262 488491764))) (.spC (.spT (.lf 568887365 585183070) (.lf 611912460 629403306)) (.spT (.lf 562333812 575090506) (.lf 603595203 618709690))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B0a_sub_208_p0 c4_B0a_sub_208_p1)

private theorem c4_B0a_sub_209_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 795233746 829136832) (.lf 795233746 829136832)) (.lf 958051000 1009092745)) (.spT (.lf 770629884 797984025) (.lf 932079341 970252260))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_209_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1118852875 1188735913) (.lf 1275679533 1364288143)) (.spT (.lf 1088729913 1140427541) (.lf 1243611993 1308975686))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_209 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 795233746 829136832) (.lf 795233746 829136832)) (.lf 958051000 1009092745)) (.spT (.lf 770629884 797984025) (.lf 932079341 970252260))) (.spC (.spT (.lf 1118852875 1188735913) (.lf 1275679533 1364288143)) (.spT (.lf 1088729913 1140427541) (.lf 1243611993 1308975686)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_209_p0 c4_B0a_sub_209_p1)

private theorem c4_B0a_sub_210_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1423812383 1536068432) (.lf 1499983415 1623958085)) (.spT (.lf 1390828312 1474398627) (.lf 1465234765 1560252226))) (.spC (.spT (.lf 1782031579 1959960706) (.lf 1851642188 2043493437)) (.lf 1744189210 1880835752))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_210_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 2045719947 2291485016) (.lf 2105653148 2367400405)) (.lf 2006227283 2190778725)) (.spC (.spT (.lf 2229642397 2521407960) (.spC (.lf 2357568669 2705957336) (.lf 2344985757 2672402904))) (.spT (.lf 2250613917 2483659224) (.lf 2305139869 2554962392)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_210 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1423812383 1536068432) (.lf 1499983415 1623958085)) (.spT (.lf 1390828312 1474398627) (.lf 1465234765 1560252226))) (.spC (.spT (.lf 1782031579 1959960706) (.lf 1851642188 2043493437)) (.lf 1744189210 1880835752))) (.spT (.spC (.spT (.lf 2045719947 2291485016) (.lf 2105653148 2367400405)) (.lf 2006227283 2190778725)) (.spC (.spT (.lf 2229642397 2521407960) (.spC (.lf 2357568669 2705957336) (.lf 2344985757 2672402904))) (.spT (.lf 2250613917 2483659224) (.lf 2305139869 2554962392))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0a_sub_210_p0 c4_B0a_sub_210_p1)

theorem c4_B0a_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42464224 42464224) (.lf 53887419 53887419)) (.spT (.lf 42351460 42351460) (.lf 53744321 53744321))) (.spC (.spT (.lf 42240566 42240566) (.lf 53603595 53603595)) (.spT (.lf 42131513 42131513) (.lf 53465206 53465206)))) (.spC (.spC (.spT (.lf 42024274 42024274) (.lf 53329119 53329119)) (.spT (.lf 41918823 41918823) (.lf 53195301 53195301))) (.spC (.spT (.lf 41815133 41815133) (.lf 53063718 53063718)) (.spT (.lf 41713180 41713180) (.lf 52934338 52934338))))) (.spC (.spC (.spC (.spT (.lf 41612939 41612939) (.lf 52807131 52807131)) (.spT (.lf 41514385 41514385) (.lf 52682066 52682066))) (.spC (.spT (.lf 41417496 41417496) (.lf 52559114 52559114)) (.spT (.lf 41322249 41322249) (.lf 52438244 52438244)))) (.spC (.spC (.spT (.lf 41228621 41228621) (.lf 52319430 52319430)) (.spT (.lf 41136591 41136591) (.lf 52202643 52202643))) (.spC (.spT (.lf 41046138 41046138) (.lf 52087857 52087857)) (.spT (.lf 40957240 40957240) (.lf 51975045 51975045)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40869878 40869878) (.lf 51864182 51864182)) (.spT (.lf 40784033 40784033) (.lf 51755244 51755244))) (.spC (.spT (.lf 40699685 40699685) (.lf 51648205 51648205)) (.spT (.lf 40616815 40616815) (.lf 51543043 51543043)))) (.spC (.spC (.spT (.lf 40535405 40535405) (.lf 51439733 51439733)) (.spT (.lf 40455438 40455438) (.lf 51338254 51338254))) (.spC (.spT (.lf 40376895 40376895) (.lf 51238583 51238583)) (.spT (.lf 40299761 40299761) (.lf 51140700 51140700))))) (.spC (.spC (.spC (.spT (.lf 40224019 40224019) (.lf 51044582 51044582)) (.spT (.lf 40149653 40149653) (.lf 50950211 50950211))) (.spC (.spT (.lf 40076646 40076646) (.lf 50857565 50857565)) (.spT (.lf 40004984 40004984) (.lf 50766625 50766625)))) (.spC (.spC (.spT (.lf 39934652 39934652) (.lf 50677373 50677373)) (.spT (.lf 39865635 39865635) (.lf 50589791 50589791))) (.spC (.spT (.lf 39797920 39797920) (.lf 50503859 50503859)) (.spT (.lf 39731491 39731491) (.lf 50419560 50419560))))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 65310614 65310614) (.lf 70781286 71246098)) (.spT (.lf 65137182 65137182) (.lf 70574323 71039136))) (.lf 93743447 93743447)) (.spT (.spC (.spT (.lf 64966624 64966624) (.lf 70378749 70867498)) (.spT (.lf 64798899 64798899) (.lf 70241291 70695675))) (.lf 93253160 93253160))) (.spC (.spT (.spC (.spT (.lf 64633964 64633964) (.lf 70023832 70489581)) (.spT (.lf 64471778 64471778) (.lf 69887200 70352949))) (.lf 92779035 92779035)) (.spT (.spC (.spT (.lf 64312302 64312302) (.lf 69716776 70172010)) (.spT (.lf 64155497 64155497) (.lf 69546901 69968159))) (.lf 92320602 92320602)))) (.spC (.spC (.spT (.spC (.spT (.lf 64001324 64001324) (.lf 69346464 69800474)) (.spT (.lf 63849747 63849747) (.lf 69211154 69631336))) (.lf 91877415 91877415)) (.spT (.spC (.spT (.lf 63700731 63700731) (.lf 69042510 69445812)) (.spT (.lf 63554239 63554239) (.lf 68907859 69311161))) (.lf 91449050 91449050))) (.spC (.spT (.spC (.spT (.lf 63410238 63410238) (.lf 68739411 69126911)) (.spT (.lf 63268694 63268694) (.lf 68605416 68992916))) (.lf 91035103 91035103)) (.spT (.spC (.spT (.lf 63129576 63129576) (.lf 68438053 68836752)) (.spT (.lf 62992850 62992850) (.lf 68304580 68669912))) (.lf 90635191 90635191))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62858486 62858486) (.lf 68141052 68528376)) (.spT (.lf 62726455 62726455) (.lf 68008094 68362179))) (.lf 90248948 90248948)) (.spT (.spC (.spT (.lf 62596726 62596726) (.lf 67875427 68219340)) (.spT (.lf 62469270 62469270) (.lf 67743052 68086965))) (.lf 89876028 89876028))) (.spC (.spT (.spC (.spT (.lf 62344061 62344061) (.lf 67610804 67971033)) (.spT (.lf 62221070 62221070) (.lf 67478945 67806209))) (.lf 89516100 89516100)) (.spT (.spC (.spT (.lf 62100271 62100271) (.lf 67347214 67674864)) (.spT (.lf 61981638 61981638) (.lf 67215869 67543519))) (.lf 89168851 89168851)))) (.spC (.spC (.spT (.spC (.spT (.lf 61865145 61865145) (.lf 67084797 67429626)) (.spT (.lf 61750769 61750769) (.lf 66986624 67298729))) (.lf 88833980 88833980)) (.spT (.spC (.spT (.lf 61638483 61638483) (.lf 66855950 67168314)) (.spT (.lf 61528266 61528266) (.lf 66725500 67037864))) (.lf 88511205 88511205))) (.spC (.spT (.spC (.spT (.lf 61420095 61420095) (.lf 66627772 66902734)) (.spT (.lf 61313946 61313946) (.lf 66530268 66805230))) (.lf 88200254 88200254)) (.spT (.spC (.spT (.lf 61209798 61209798) (.lf 66400484 66708094)) (.spT (.lf 61107629 61107629) (.lf 66303312 66578532))) (.lf 87900870 87900870)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 116559376 116559376) (.lf 127317293 128524434)) (.spT (.lf 115949759 115949759) (.lf 126698045 127843262))) (.spC (.lf 171823212 173968928) (.lf 171823212 173968928))) (.spT (.spC (.spT (.lf 115360238 115360238) (.lf 126045677 127213406)) (.spT (.lf 114790229 114790229) (.lf 125307128 126536403))) (.spC (.lf 169988207 172127681) (.lf 169988207 172127681)))) (.spC (.spT (.spC (.spT (.lf 114239176 114239176) (.lf 124780740 125910754)) (.spT (.lf 113706553 113706553) (.lf 124294265 125302660))) (.spC (.lf 168626641 170615535) (.lf 168626641 170615535))) (.spT (.spC (.spT (.lf 113191856 113191856) (.lf 123763727 124796754)) (.spT (.lf 112694611 112694611) (.lf 123162348 124135237))) (.spC (.lf 167432685 168990048) (.lf 167432685 168990048))))) (.spC (.spC (.spT (.spC (.spT (.lf 112214362 112214362) (.lf 122686070 123654142)) (.spT (.lf 111750678 111750678) (.lf 122208693 123057420))) (.lf 165573068 167343002)) (.spT (.spC (.spT (.lf 111303148 111303148) (.lf 121672107 122571913)) (.spT (.lf 110871383 110871383) (.lf 121257652 122098251))) (.spC (.lf 164843352 165979990) (.lf 164843352 165979990)))) (.spC (.spT (.spC (.spT (.lf 110455009 110455009) (.lf 120785261 121617758)) (.spT (.lf 110053675 110053675) (.lf 120373828 121206324))) (.lf 163641839 164709441)) (.spT (.spC (.spT (.lf 109667042 109667042) (.lf 119962394 120727388)) (.spT (.lf 109294792 109294792) (.lf 119553763 120318757))) (.lf 163054157 163054157))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 218652961 218652961) (.lf 264164491 264164491)) (.spT (.lf 216435082 216435082) (.lf 261484972 261484972))) (.spC (.spT (.lf 309676021 309676021) (.lf 328116999 335009178)) (.spT (.lf 306534862 306534862) (.lf 325244379 331498199)))) (.spT (.spC (.spT (.lf 214361936 214361936) (.lf 258980310 258980310)) (.spT (.lf 212425576 212425576) (.lf 256640906 256640906))) (.spC (.lf 320518416 326204123) (.spT (.lf 300856237 300856237) (.lf 319579398 324952098))))) (.spC (.spT (.spC (.spT (.lf 210618817 210618817) (.lf 254458080 254458080)) (.spT (.lf 208935159 208935159) (.lf 252423977 252423977))) (.spC (.lf 315571044 320430134) (.spT (.lf 295912795 295912795) (.lf 314646519 319505610)))) (.spT (.spC (.spT (.lf 207368719 207368719) (.lf 250531490 250531490)) (.spT (.lf 205914171 205914171) (.lf 248774185 248774185))) (.spC (.lf 311132848 315447504) (.spT (.lf 291634200 291634200) (.lf 310525166 314535982)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 414537787 425321793) (.lf 502280126 516645452)) (.spT (.lf 407349270 416839447) (.lf 493570066 506579459))) (.spC (.spT (.lf 588440608 608672423) (.lf 631617592 654316663)) (.spT (.lf 579409114 596028331) (.lf 620622314 640877990)))) (.spT (.spC (.spT (.lf 401739703 408979938) (.lf 485724080 497293407)) (.spT (.lf 395403870 402237356) (.lf 478242262 488491764))) (.spC (.spT (.lf 568887365 585183070) (.lf 611912460 629403306)) (.spT (.lf 562333812 575090506) (.lf 603595203 618709690))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 795233746 829136832) (.lf 795233746 829136832)) (.lf 958051000 1009092745)) (.spT (.lf 770629884 797984025) (.lf 932079341 970252260))) (.spC (.spT (.lf 1118852875 1188735913) (.lf 1275679533 1364288143)) (.spT (.lf 1088729913 1140427541) (.lf 1243611993 1308975686)))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1423812383 1536068432) (.lf 1499983415 1623958085)) (.spT (.lf 1390828312 1474398627) (.lf 1465234765 1560252226))) (.spC (.spT (.lf 1782031579 1959960706) (.lf 1851642188 2043493437)) (.lf 1744189210 1880835752))) (.spT (.spC (.spT (.lf 2045719947 2291485016) (.lf 2105653148 2367400405)) (.lf 2006227283 2190778725)) (.spC (.spT (.lf 2229642397 2521407960) (.spC (.lf 2357568669 2705957336) (.lf 2344985757 2672402904))) (.spT (.lf 2250613917 2483659224) (.lf 2305139869 2554962392))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B0a_sub_204, c4_B0a_sub_205, c4_B0a_sub_206, c4_B0a_sub_207, c4_B0a_sub_208, c4_B0a_sub_209, c4_B0a_sub_210, c4_B0a_bot_s2_1⟩
