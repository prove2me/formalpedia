-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:27.802998+00:00
-- url     : https://prove2.me/submissions/3d4ae1c1-dd9f-4dbf-b966-f98807c19c5c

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

private theorem c4_B0a_sub_12_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 92809228 95517104) (.lf 92809228 95517104)) (.spC (.lf 123745638 128572445) (.lf 123745638 128572445))) (.spT (.lf 93364057 93364057) (.lf 107802685 111305315))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_12_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 92775308 92775308) (.lf 107226193 110676005)) (.spT (.lf 92279191 92279191) (.lf 106808157 110153460))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_12_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 91860451 91860451) (.lf 106394973 109740068)) (.spT (.lf 91506916 91506916) (.lf 106135473 109428668))) (.spC (.spT (.lf 91208761 91208761) (.lf 105876984 109118582)) (.spT (.lf 90957973 90957973) (.lf 105670395 108911992)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_12_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90747954 90747954) (.lf 105470292 108713626)) (.spT (.lf 90573230 90573230) (.lf 105367344 108559204))) (.spC (.spT (.lf 90429220 90429220) (.lf 105264496 108404932)) (.spT (.lf 90312065 90312065) (.lf 105213123 108353559)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_12_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90218494 90218494) (.lf 105161899 108251062)) (.spT (.lf 90145716 90145716) (.lf 105110576 108199739))) (.spC (.spT (.lf 90091339 90091339) (.lf 105110576 108199739)) (.spT (.lf 90053300 90053300) (.lf 105110576 108199739)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_12 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 92809228 95517104) (.lf 92809228 95517104)) (.spC (.lf 123745638 128572445) (.lf 123745638 128572445))) (.spT (.lf 93364057 93364057) (.lf 107802685 111305315))) (.spC (.spT (.lf 92775308 92775308) (.lf 107226193 110676005)) (.spT (.lf 92279191 92279191) (.lf 106808157 110153460)))) (.spC (.spC (.spT (.lf 91860451 91860451) (.lf 106394973 109740068)) (.spT (.lf 91506916 91506916) (.lf 106135473 109428668))) (.spC (.spT (.lf 91208761 91208761) (.lf 105876984 109118582)) (.spT (.lf 90957973 90957973) (.lf 105670395 108911992))))) (.spC (.spC (.spC (.spT (.lf 90747954 90747954) (.lf 105470292 108713626)) (.spT (.lf 90573230 90573230) (.lf 105367344 108559204))) (.spC (.spT (.lf 90429220 90429220) (.lf 105264496 108404932)) (.spT (.lf 90312065 90312065) (.lf 105213123 108353559)))) (.spC (.spC (.spT (.lf 90218494 90218494) (.lf 105161899 108251062)) (.spT (.lf 90145716 90145716) (.lf 105110576 108199739))) (.spC (.spT (.lf 90091339 90091339) (.lf 105110576 108199739)) (.spT (.lf 90053300 90053300) (.lf 105110576 108199739)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0a_sub_12_p0 c4_B0a_sub_12_p1) c4_B0a_sub_12_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B0a_sub_12_p3 c4_B0a_sub_12_p4))

private theorem c4_B0a_sub_13_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 170107183 179362444) (.lf 170107183 179362444)) (.spC (.lf 230467797 247562098) (.lf 230467797 247562098))) (.spT (.spC (.lf 169279008 177671745) (.lf 169279008 177671745)) (.lf 199702424 211995599))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_13_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 168949674 177155356) (.lf 168949674 177155356)) (.lf 199313901 211412433)) (.spT (.lf 168088989 176880119) (.lf 199216579 211120469))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_13_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 168170783 176863457) (.lf 199313521 211120469)) (.spT (.lf 168417368 176910643) (.lf 199605769 211217885))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_13_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 168746148 177135823) (.lf 168746148 177135823)) (.lf 199995434 211510038)) (.spT (.spC (.lf 169076052 176676859) (.lf 169076052 176676859)) (.lf 200386432 211901036))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_13 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 170107183 179362444) (.lf 170107183 179362444)) (.spC (.lf 230467797 247562098) (.lf 230467797 247562098))) (.spT (.spC (.lf 169279008 177671745) (.lf 169279008 177671745)) (.lf 199702424 211995599))) (.spC (.spT (.spC (.lf 168949674 177155356) (.lf 168949674 177155356)) (.lf 199313901 211412433)) (.spT (.lf 168088989 176880119) (.lf 199216579 211120469)))) (.spC (.spC (.spT (.lf 168170783 176863457) (.lf 199313521 211120469)) (.spT (.lf 168417368 176910643) (.lf 199605769 211217885))) (.spC (.spT (.spC (.lf 168746148 177135823) (.lf 168746148 177135823)) (.lf 199995434 211510038)) (.spT (.spC (.lf 169076052 176676859) (.lf 169076052 176676859)) (.lf 200386432 211901036))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B0a_sub_13_p0 c4_B0a_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B0a_sub_13_p2 c4_B0a_sub_13_p3))

private theorem c4_B0a_sub_14_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 319152530 352700776) (.lf 319152530 352700776)) (.spC (.lf 434402055 498979020) (.lf 434402055 498979020))) (.spT (.spC (.lf 319776485 352189481) (.lf 319776485 352189481)) (.lf 378994352 424731368))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_14_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 321336370 352943783) (.lf 321336370 352943783)) (.lf 380843105 425839534)) (.spT (.spC (.lf 323382096 354531261) (.lf 323382096 354531261)) (.lf 441656103 502748055))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_14 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 319152530 352700776) (.lf 319152530 352700776)) (.spC (.lf 434402055 498979020) (.lf 434402055 498979020))) (.spT (.spC (.lf 319776485 352189481) (.lf 319776485 352189481)) (.lf 378994352 424731368))) (.spC (.spT (.spC (.lf 321336370 352943783) (.lf 321336370 352943783)) (.lf 380843105 425839534)) (.spT (.spC (.lf 323382096 354531261) (.lf 323382096 354531261)) (.lf 441656103 502748055)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B0a_sub_14_p0 c4_B0a_sub_14_p1)

theorem c4_B0a_sub_15 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 603315377 730308798) (.lf 603315377 730308798)) (.lf 711745329 894343855)) (.spT (.spC (.lf 610422592 734562708) (.spT (.lf 559392741 658926131) (.lf 614611767 738153429))) (.lf 830267389 1076439624))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_16 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1131874413 1638282254) (.spT (.lf 1040666088 1446996929) (.lf 1138506490 1647125023))) (.lf 1317090226 2060162717)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0a_sub_18_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15965751 15965751) (.lf 17984079 18072853)) (.spT (.lf 15916047 15916047) (.lf 17940194 18028968))) (.spT (.lf 15842226 15842226) (.lf 17870285 17959009))) (.lf 26226442 26226442)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15745143 15745143) (.lf 17771200 17855669)) (.spT (.lf 15649564 15649564) (.lf 17684764 17760590))) (.lf 26044290 26044290)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15555454 15555454) (.lf 17581635 17664457)) (.spT (.lf 15462780 15462780) (.lf 17496079 17578902))) (.lf 25868085 25868085)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15371510 15371510) (.lf 17402463 17485635)) (.spT (.lf 15281610 15281610) (.lf 17317614 17400787))) (.lf 25697553 25697553)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15193050 15193050) (.lf 17225847 17309207)) (.spT (.lf 15105801 15105801) (.lf 17141901 17225261))) (.lf 25532438 25532438)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15019833 15019833) (.lf 17058768 17140378)) (.spT (.lf 14935118 14935118) (.lf 16975635 17048932))) (.lf 25372497 25372497)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14851629 14851629) (.lf 16893097 16974960)) (.spT (.lf 14769339 14769339) (.lf 16811012 16884666))) (.lf 25217502 25217502)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14688223 14688223) (.lf 16737196 16811189)) (.spT (.lf 14608255 14608255) (.lf 16655710 16729703))) (.lf 25067238 25067238)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14529411 14529411) (.lf 16576140 16650660)) (.spT (.lf 14451668 14451668) (.lf 16503509 16578028))) (.lf 24921504 24921504)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14375002 14375002) (.lf 16422960 16489916)) (.spT (.lf 14299391 14299391) (.lf 16358996 16425952))) (.lf 24780106 24780106)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14224813 14224813) (.lf 16287262 16348177)) (.spT (.lf 14151247 14151247) (.lf 16207890 16284679))) (.lf 24642867 24642867)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14078674 14078674) (.lf 16136238 16201857)) (.spT (.lf 14007071 14007071) (.lf 16065602 16131222))) (.lf 24509613 24509613)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p12 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13936421 13936421) (.lf 15995412 16061298)) (.spT (.lf 13866705 13866705) (.lf 15933051 15991142))) (.lf 24380185 24380185)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p13 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13797903 13797903) (.lf 15862173 15936204)) (.spT (.lf 13729998 13729998) (.lf 15792805 15859128))) (.lf 24254428 24254428)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p14 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13662972 13662972) (.lf 15731045 15797081)) (.spT (.lf 13596808 13596808) (.lf 15669775 15728153))) (.lf 24132199 24132199)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_18_p15 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13531490 13531490) (.lf 15601088 15667371)) (.spT (.lf 13467002 13467002) (.lf 15540206 15598878))) (.lf 24013360 24013360)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_18 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 15965751 15965751) (.lf 17984079 18072853)) (.spT (.lf 15916047 15916047) (.lf 17940194 18028968))) (.spT (.lf 15842226 15842226) (.lf 17870285 17959009))) (.lf 26226442 26226442)) (.spT (.spC (.spT (.lf 15745143 15745143) (.lf 17771200 17855669)) (.spT (.lf 15649564 15649564) (.lf 17684764 17760590))) (.lf 26044290 26044290))) (.spC (.spT (.spC (.spT (.lf 15555454 15555454) (.lf 17581635 17664457)) (.spT (.lf 15462780 15462780) (.lf 17496079 17578902))) (.lf 25868085 25868085)) (.spT (.spC (.spT (.lf 15371510 15371510) (.lf 17402463 17485635)) (.spT (.lf 15281610 15281610) (.lf 17317614 17400787))) (.lf 25697553 25697553)))) (.spC (.spC (.spT (.spC (.spT (.lf 15193050 15193050) (.lf 17225847 17309207)) (.spT (.lf 15105801 15105801) (.lf 17141901 17225261))) (.lf 25532438 25532438)) (.spT (.spC (.spT (.lf 15019833 15019833) (.lf 17058768 17140378)) (.spT (.lf 14935118 14935118) (.lf 16975635 17048932))) (.lf 25372497 25372497))) (.spC (.spT (.spC (.spT (.lf 14851629 14851629) (.lf 16893097 16974960)) (.spT (.lf 14769339 14769339) (.lf 16811012 16884666))) (.lf 25217502 25217502)) (.spT (.spC (.spT (.lf 14688223 14688223) (.lf 16737196 16811189)) (.spT (.lf 14608255 14608255) (.lf 16655710 16729703))) (.lf 25067238 25067238))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14529411 14529411) (.lf 16576140 16650660)) (.spT (.lf 14451668 14451668) (.lf 16503509 16578028))) (.lf 24921504 24921504)) (.spT (.spC (.spT (.lf 14375002 14375002) (.lf 16422960 16489916)) (.spT (.lf 14299391 14299391) (.lf 16358996 16425952))) (.lf 24780106 24780106))) (.spC (.spT (.spC (.spT (.lf 14224813 14224813) (.lf 16287262 16348177)) (.spT (.lf 14151247 14151247) (.lf 16207890 16284679))) (.lf 24642867 24642867)) (.spT (.spC (.spT (.lf 14078674 14078674) (.lf 16136238 16201857)) (.spT (.lf 14007071 14007071) (.lf 16065602 16131222))) (.lf 24509613 24509613)))) (.spC (.spC (.spT (.spC (.spT (.lf 13936421 13936421) (.lf 15995412 16061298)) (.spT (.lf 13866705 13866705) (.lf 15933051 15991142))) (.lf 24380185 24380185)) (.spT (.spC (.spT (.lf 13797903 13797903) (.lf 15862173 15936204)) (.spT (.lf 13729998 13729998) (.lf 15792805 15859128))) (.lf 24254428 24254428))) (.spC (.spT (.spC (.spT (.lf 13662972 13662972) (.lf 15731045 15797081)) (.spT (.lf 13596808 13596808) (.lf 15669775 15728153))) (.lf 24132199 24132199)) (.spT (.spC (.spT (.lf 13531490 13531490) (.lf 15601088 15667371)) (.spT (.lf 13467002 13467002) (.lf 15540206 15598878))) (.lf 24013360 24013360)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p0 c4_B0a_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p2 c4_B0a_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p4 c4_B0a_sub_18_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p6 c4_B0a_sub_18_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p8 c4_B0a_sub_18_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p10 c4_B0a_sub_18_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p12 c4_B0a_sub_18_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B0a_sub_18_p14 c4_B0a_sub_18_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 92809228 95517104) (.lf 92809228 95517104)) (.spC (.lf 123745638 128572445) (.lf 123745638 128572445))) (.spT (.lf 93364057 93364057) (.lf 107802685 111305315))) (.spC (.spT (.lf 92775308 92775308) (.lf 107226193 110676005)) (.spT (.lf 92279191 92279191) (.lf 106808157 110153460)))) (.spC (.spC (.spT (.lf 91860451 91860451) (.lf 106394973 109740068)) (.spT (.lf 91506916 91506916) (.lf 106135473 109428668))) (.spC (.spT (.lf 91208761 91208761) (.lf 105876984 109118582)) (.spT (.lf 90957973 90957973) (.lf 105670395 108911992))))) (.spC (.spC (.spC (.spT (.lf 90747954 90747954) (.lf 105470292 108713626)) (.spT (.lf 90573230 90573230) (.lf 105367344 108559204))) (.spC (.spT (.lf 90429220 90429220) (.lf 105264496 108404932)) (.spT (.lf 90312065 90312065) (.lf 105213123 108353559)))) (.spC (.spC (.spT (.lf 90218494 90218494) (.lf 105161899 108251062)) (.spT (.lf 90145716 90145716) (.lf 105110576 108199739))) (.spC (.spT (.lf 90091339 90091339) (.lf 105110576 108199739)) (.spT (.lf 90053300 90053300) (.lf 105110576 108199739)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 170107183 179362444) (.lf 170107183 179362444)) (.spC (.lf 230467797 247562098) (.lf 230467797 247562098))) (.spT (.spC (.lf 169279008 177671745) (.lf 169279008 177671745)) (.lf 199702424 211995599))) (.spC (.spT (.spC (.lf 168949674 177155356) (.lf 168949674 177155356)) (.lf 199313901 211412433)) (.spT (.lf 168088989 176880119) (.lf 199216579 211120469)))) (.spC (.spC (.spT (.lf 168170783 176863457) (.lf 199313521 211120469)) (.spT (.lf 168417368 176910643) (.lf 199605769 211217885))) (.spC (.spT (.spC (.lf 168746148 177135823) (.lf 168746148 177135823)) (.lf 199995434 211510038)) (.spT (.spC (.lf 169076052 176676859) (.lf 169076052 176676859)) (.lf 200386432 211901036))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 319152530 352700776) (.lf 319152530 352700776)) (.spC (.lf 434402055 498979020) (.lf 434402055 498979020))) (.spT (.spC (.lf 319776485 352189481) (.lf 319776485 352189481)) (.lf 378994352 424731368))) (.spC (.spT (.spC (.lf 321336370 352943783) (.lf 321336370 352943783)) (.lf 380843105 425839534)) (.spT (.spC (.lf 323382096 354531261) (.lf 323382096 354531261)) (.lf 441656103 502748055)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 603315377 730308798) (.lf 603315377 730308798)) (.lf 711745329 894343855)) (.spT (.spC (.lf 610422592 734562708) (.spT (.lf 559392741 658926131) (.lf 614611767 738153429))) (.lf 830267389 1076439624))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1131874413 1638282254) (.spT (.lf 1040666088 1446996929) (.lf 1138506490 1647125023))) (.lf 1317090226 2060162717)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 15965751 15965751) (.lf 17984079 18072853)) (.spT (.lf 15916047 15916047) (.lf 17940194 18028968))) (.spT (.lf 15842226 15842226) (.lf 17870285 17959009))) (.lf 26226442 26226442)) (.spT (.spC (.spT (.lf 15745143 15745143) (.lf 17771200 17855669)) (.spT (.lf 15649564 15649564) (.lf 17684764 17760590))) (.lf 26044290 26044290))) (.spC (.spT (.spC (.spT (.lf 15555454 15555454) (.lf 17581635 17664457)) (.spT (.lf 15462780 15462780) (.lf 17496079 17578902))) (.lf 25868085 25868085)) (.spT (.spC (.spT (.lf 15371510 15371510) (.lf 17402463 17485635)) (.spT (.lf 15281610 15281610) (.lf 17317614 17400787))) (.lf 25697553 25697553)))) (.spC (.spC (.spT (.spC (.spT (.lf 15193050 15193050) (.lf 17225847 17309207)) (.spT (.lf 15105801 15105801) (.lf 17141901 17225261))) (.lf 25532438 25532438)) (.spT (.spC (.spT (.lf 15019833 15019833) (.lf 17058768 17140378)) (.spT (.lf 14935118 14935118) (.lf 16975635 17048932))) (.lf 25372497 25372497))) (.spC (.spT (.spC (.spT (.lf 14851629 14851629) (.lf 16893097 16974960)) (.spT (.lf 14769339 14769339) (.lf 16811012 16884666))) (.lf 25217502 25217502)) (.spT (.spC (.spT (.lf 14688223 14688223) (.lf 16737196 16811189)) (.spT (.lf 14608255 14608255) (.lf 16655710 16729703))) (.lf 25067238 25067238))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14529411 14529411) (.lf 16576140 16650660)) (.spT (.lf 14451668 14451668) (.lf 16503509 16578028))) (.lf 24921504 24921504)) (.spT (.spC (.spT (.lf 14375002 14375002) (.lf 16422960 16489916)) (.spT (.lf 14299391 14299391) (.lf 16358996 16425952))) (.lf 24780106 24780106))) (.spC (.spT (.spC (.spT (.lf 14224813 14224813) (.lf 16287262 16348177)) (.spT (.lf 14151247 14151247) (.lf 16207890 16284679))) (.lf 24642867 24642867)) (.spT (.spC (.spT (.lf 14078674 14078674) (.lf 16136238 16201857)) (.spT (.lf 14007071 14007071) (.lf 16065602 16131222))) (.lf 24509613 24509613)))) (.spC (.spC (.spT (.spC (.spT (.lf 13936421 13936421) (.lf 15995412 16061298)) (.spT (.lf 13866705 13866705) (.lf 15933051 15991142))) (.lf 24380185 24380185)) (.spT (.spC (.spT (.lf 13797903 13797903) (.lf 15862173 15936204)) (.spT (.lf 13729998 13729998) (.lf 15792805 15859128))) (.lf 24254428 24254428))) (.spC (.spT (.spC (.spT (.lf 13662972 13662972) (.lf 15731045 15797081)) (.spT (.lf 13596808 13596808) (.lf 15669775 15728153))) (.lf 24132199 24132199)) (.spT (.spC (.spT (.lf 13531490 13531490) (.lf 15601088 15667371)) (.spT (.lf 13467002 13467002) (.lf 15540206 15598878))) (.lf 24013360 24013360)))))) = true) :=
  ⟨c4_B0a_sub_12, c4_B0a_sub_13, c4_B0a_sub_14, c4_B0a_sub_15, c4_B0a_sub_16, c4_B0a_bot_s0_2, c4_B0a_sub_18⟩
