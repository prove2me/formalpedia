-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:23.922234+00:00
-- url     : https://prove2.me/submissions/d30685e3-c994-44bc-84b3-bd2b07bc9cbb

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_109_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 219174424 245728601) (.lf 219174424 245728601)) (.lf 300350136 339080670)) (.spT (.spC (.lf 218321605 241361853) (.lf 218321605 241361853)) (.lf 299181459 331318440))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_109_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 218108400 237362291) (.lf 218001902 236616803)) (.lf 298889289 326221269)) (.spT (.spC (.lf 218108400 234076372) (.lf 218108400 233011390)) (.lf 298889289 319906067))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_109_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197848869 210004015) (.lf 218315993 231323936)) (.spT (.lf 198042270 208489321) (.lf 218529401 229830083))) (.lf 299466216 316094185)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_109_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.lf 219170250 227568060) (.spT (.lf 198817007 206144231) (.lf 219384283 227139993))) (.lf 300344416 312293596)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_109_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199632372 204939840) (.lf 219810268 225976369)) (.spT (.lf 200003662 203909227) (.lf 220456136 224792279))) (.lf 302106556 309237472)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_109_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200471243 202863776) (.lf 221209648 223818205)) (.spT (.lf 201276370 202044910) (.lf 221858991 222844190))) (.lf 303732374 306393039)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_109 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 219174424 245728601) (.lf 219174424 245728601)) (.lf 300350136 339080670)) (.spT (.spC (.lf 218321605 241361853) (.lf 218321605 241361853)) (.lf 299181459 331318440))) (.spC (.spT (.spC (.lf 218108400 237362291) (.lf 218001902 236616803)) (.lf 298889289 326221269)) (.spT (.spC (.lf 218108400 234076372) (.lf 218108400 233011390)) (.lf 298889289 319906067)))) (.spC (.spC (.spT (.spC (.spT (.lf 197848869 210004015) (.lf 218315993 231323936)) (.spT (.lf 198042270 208489321) (.lf 218529401 229830083))) (.lf 299466216 316094185)) (.spT (.spC (.lf 219170250 227568060) (.spT (.lf 198817007 206144231) (.lf 219384283 227139993))) (.lf 300344416 312293596))) (.spC (.spT (.spC (.spT (.lf 199632372 204939840) (.lf 219810268 225976369)) (.spT (.lf 200003662 203909227) (.lf 220456136 224792279))) (.lf 302106556 309237472)) (.spT (.spC (.spT (.lf 200471243 202863776) (.lf 221209648 223818205)) (.spT (.lf 201276370 202044910) (.lf 221858991 222844190))) (.lf 303732374 306393039))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B11_sub_109_p0 c4_B11_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B11_sub_109_p2 c4_B11_sub_109_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B11_sub_109_p4 c4_B11_sub_109_p5)))

private theorem c4_B11_sub_110_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 380382914 429830078) (.lf 420639421 475015953)) (.spT (.lf 379267422 420916579) (.lf 419405875 465969944))) (.lf 576995271 649418135)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_110_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 378173434 413446661) (.lf 419101295 457648751)) (.spT (.lf 378807298 406933706) (.lf 418897055 450296097))) (.lf 575870524 625897241)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_110_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 379625515 401321415) (.lf 419801865 443957542)) (.spT (.lf 381565496 396662565) (.lf 421037788 438601876))) (.lf 578106825 606778961)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_110_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382695951 392214016) (.lf 423197251 433541872)) (.spT (.lf 385317156 388622294) (.lf 426095862 429400999))) (.lf 584760645 594336797)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_110 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 380382914 429830078) (.lf 420639421 475015953)) (.spT (.lf 379267422 420916579) (.lf 419405875 465969944))) (.lf 576995271 649418135)) (.spT (.spC (.spT (.lf 378173434 413446661) (.lf 419101295 457648751)) (.spT (.lf 378807298 406933706) (.lf 418897055 450296097))) (.lf 575870524 625897241))) (.spC (.spT (.spC (.spT (.lf 379625515 401321415) (.lf 419801865 443957542)) (.spT (.lf 381565496 396662565) (.lf 421037788 438601876))) (.lf 578106825 606778961)) (.spT (.spC (.spT (.lf 382695951 392214016) (.lf 423197251 433541872)) (.spT (.lf 385317156 388622294) (.lf 426095862 429400999))) (.lf 584760645 594336797)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B11_sub_110_p0 c4_B11_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B11_sub_110_p2 c4_B11_sub_110_p3))

private theorem c4_B11_sub_111_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 731742308 823121939) (.lf 807439788 909858635)) (.spT (.lf 731742308 794673661) (.lf 807439788 878256295))) (.spC (.lf 1103547889 1224287356) (.lf 1103547889 1224287356))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_111_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 735497134 772232716) (.lf 811583044 853073996)) (.spT (.lf 742707890 755545410) (.lf 819539741 833977925))) (.lf 1116530805 1155015894)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_111 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 731742308 823121939) (.lf 807439788 909858635)) (.spT (.lf 731742308 794673661) (.lf 807439788 878256295))) (.spC (.lf 1103547889 1224287356) (.lf 1103547889 1224287356))) (.spT (.spC (.spT (.lf 735497134 772232716) (.lf 811583044 853073996)) (.spT (.lf 742707890 755545410) (.lf 819539741 833977925))) (.lf 1116530805 1155015894))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B11_sub_111_p0 c4_B11_sub_111_p1)

private theorem c4_B11_sub_112_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1382382600 1543596313) (.lf 1649366364 1846177912)) (.spT (.lf 1401319348 1452418948) (.lf 1674967547 1738095639))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_112_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1901177903 2137175707) (.spC (.lf 2137839053 2409336029) (.lf 2137839053 2409336029))) (.spT (.lf 1932786967 2009871536) (.spC (.spT (.lf 2162876623 2294126727) (.lf 2221596879 2357041287)) (.spT (.lf 2196431055 2239600775) (.lf 2255151311 2300418183))))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_112 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1382382600 1543596313) (.lf 1649366364 1846177912)) (.spT (.lf 1401319348 1452418948) (.lf 1674967547 1738095639))) (.spC (.spT (.lf 1901177903 2137175707) (.spC (.lf 2137839053 2409336029) (.lf 2137839053 2409336029))) (.spT (.lf 1932786967 2009871536) (.spC (.spT (.lf 2162876623 2294126727) (.lf 2221596879 2357041287)) (.spT (.lf 2196431055 2239600775) (.lf 2255151311 2300418183)))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B11_sub_112_p0 c4_B11_sub_112_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 219174424 245728601) (.lf 219174424 245728601)) (.lf 300350136 339080670)) (.spT (.spC (.lf 218321605 241361853) (.lf 218321605 241361853)) (.lf 299181459 331318440))) (.spC (.spT (.spC (.lf 218108400 237362291) (.lf 218001902 236616803)) (.lf 298889289 326221269)) (.spT (.spC (.lf 218108400 234076372) (.lf 218108400 233011390)) (.lf 298889289 319906067)))) (.spC (.spC (.spT (.spC (.spT (.lf 197848869 210004015) (.lf 218315993 231323936)) (.spT (.lf 198042270 208489321) (.lf 218529401 229830083))) (.lf 299466216 316094185)) (.spT (.spC (.lf 219170250 227568060) (.spT (.lf 198817007 206144231) (.lf 219384283 227139993))) (.lf 300344416 312293596))) (.spC (.spT (.spC (.spT (.lf 199632372 204939840) (.lf 219810268 225976369)) (.spT (.lf 200003662 203909227) (.lf 220456136 224792279))) (.lf 302106556 309237472)) (.spT (.spC (.spT (.lf 200471243 202863776) (.lf 221209648 223818205)) (.spT (.lf 201276370 202044910) (.lf 221858991 222844190))) (.lf 303732374 306393039))))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 380382914 429830078) (.lf 420639421 475015953)) (.spT (.lf 379267422 420916579) (.lf 419405875 465969944))) (.lf 576995271 649418135)) (.spT (.spC (.spT (.lf 378173434 413446661) (.lf 419101295 457648751)) (.spT (.lf 378807298 406933706) (.lf 418897055 450296097))) (.lf 575870524 625897241))) (.spC (.spT (.spC (.spT (.lf 379625515 401321415) (.lf 419801865 443957542)) (.spT (.lf 381565496 396662565) (.lf 421037788 438601876))) (.lf 578106825 606778961)) (.spT (.spC (.spT (.lf 382695951 392214016) (.lf 423197251 433541872)) (.spT (.lf 385317156 388622294) (.lf 426095862 429400999))) (.lf 584760645 594336797)))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 731742308 823121939) (.lf 807439788 909858635)) (.spT (.lf 731742308 794673661) (.lf 807439788 878256295))) (.spC (.lf 1103547889 1224287356) (.lf 1103547889 1224287356))) (.spT (.spC (.spT (.lf 735497134 772232716) (.lf 811583044 853073996)) (.spT (.lf 742707890 755545410) (.lf 819539741 833977925))) (.lf 1116530805 1155015894))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1382382600 1543596313) (.lf 1649366364 1846177912)) (.spT (.lf 1401319348 1452418948) (.lf 1674967547 1738095639))) (.spC (.spT (.lf 1901177903 2137175707) (.spC (.lf 2137839053 2409336029) (.lf 2137839053 2409336029))) (.spT (.lf 1932786967 2009871536) (.spC (.spT (.lf 2162876623 2294126727) (.lf 2221596879 2357041287)) (.spT (.lf 2196431055 2239600775) (.lf 2255151311 2300418183)))))) = true) :=
  ⟨c4_B11_sub_109, c4_B11_sub_110, c4_B11_sub_111, c4_B11_sub_112⟩
