-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:38:58.701898+00:00
-- url     : https://prove2.me/submissions/06cfe82e-a6c4-4c9d-a623-c13c8953340a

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_91_p0 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16259776 19299222) (.lf 19094049 22581012)) (.spT (.lf 16259776 19262002) (.lf 19094049 22543792))) (.lf 30221435 35689161)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p1 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16235996 19227418) (.lf 19066124 22504409)) (.spT (.lf 16228080 19191832) (.lf 19056828 22467224))) (.lf 30095798 35562585)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p2 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16212233 19158336) (.lf 19038218 22430530)) (.spT (.lf 16196431 19115136) (.lf 19019662 22384141))) (.lf 30133068 35453962)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p3 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16188507 19086027) (.lf 19010357 22353432)) (.spT (.lf 16172729 19042890) (.lf 18991829 22307110))) (.lf 30088971 35348540)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p4 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16156804 19015575) (.lf 18973128 22276581)) (.spT (.lf 16141057 18972522) (.lf 18954636 22230350))) (.lf 30030045 35227748)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p5 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16133149 18934199) (.lf 18945349 22190431)) (.spT (.lf 16117424 18900443) (.lf 18926884 22153501))) (.lf 29986077 35122636)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p6 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16109562 18871454) (.lf 18917651 22122925)) (.spT (.lf 16093861 18837746) (.lf 18899213 22086048))) (.lf 29942238 35017784)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p7 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16085976 18793451) (.lf 18889953 22040161)) (.spT (.lf 16070297 18759793) (.lf 18871542 22003339))) (.lf 29898399 34817762)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p8 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16062487 18724375) (.lf 18862370 21966345)) (.spT (.lf 16046839 18690783) (.lf 18843995 21929594))) (.lf 29840200 34709885)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p9 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16038985 18661371) (.lf 18834771 21898597)) (.spT (.lf 16023352 18627811) (.lf 18816414 21861882))) (.lf 29811059 34620514)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p10 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16015536 18589768) (.lf 18807235 21822261)) (.spT (.lf 15999926 18565422) (.lf 18788904 21794765))) (.lf 29672674 34516413)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p11 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15992087 18594685) (.lf 18779699 21749088)) (.spT (.lf 16049787 18561152) (.lf 18761395 21712480))) (.lf 29723892 34317697)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p12 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16041897 18532073) (.lf 18752171 21681852)) (.spT (.lf 16026261 18498589) (.lf 18733894 21645298))) (.lf 29680322 34213761)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p13 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16018428 18469286) (.lf 18724738 21614457)) (.spT (.lf 15937510 18443431) (.lf 18715608 21587068))) (.lf 29651352 34219435)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p14 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15929698 18411369) (.lf 18706434 21553466)) (.spT (.lf 15914172 18377967) (.lf 18688202 21517001))) (.lf 29607931 34115768)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_91_p15 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15906375 18345773) (.lf 18679046 21483269)) (.spT (.lf 15963765 18312420) (.lf 18660840 21446858))) (.lf 29517504 33976975)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_91 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16259776 19299222) (.lf 19094049 22581012)) (.spT (.lf 16259776 19262002) (.lf 19094049 22543792))) (.lf 30221435 35689161)) (.spT (.spC (.spT (.lf 16235996 19227418) (.lf 19066124 22504409)) (.spT (.lf 16228080 19191832) (.lf 19056828 22467224))) (.lf 30095798 35562585))) (.spC (.spT (.spC (.spT (.lf 16212233 19158336) (.lf 19038218 22430530)) (.spT (.lf 16196431 19115136) (.lf 19019662 22384141))) (.lf 30133068 35453962)) (.spT (.spC (.spT (.lf 16188507 19086027) (.lf 19010357 22353432)) (.spT (.lf 16172729 19042890) (.lf 18991829 22307110))) (.lf 30088971 35348540)))) (.spC (.spC (.spT (.spC (.spT (.lf 16156804 19015575) (.lf 18973128 22276581)) (.spT (.lf 16141057 18972522) (.lf 18954636 22230350))) (.lf 30030045 35227748)) (.spT (.spC (.spT (.lf 16133149 18934199) (.lf 18945349 22190431)) (.spT (.lf 16117424 18900443) (.lf 18926884 22153501))) (.lf 29986077 35122636))) (.spC (.spT (.spC (.spT (.lf 16109562 18871454) (.lf 18917651 22122925)) (.spT (.lf 16093861 18837746) (.lf 18899213 22086048))) (.lf 29942238 35017784)) (.spT (.spC (.spT (.lf 16085976 18793451) (.lf 18889953 22040161)) (.spT (.lf 16070297 18759793) (.lf 18871542 22003339))) (.lf 29898399 34817762))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16062487 18724375) (.lf 18862370 21966345)) (.spT (.lf 16046839 18690783) (.lf 18843995 21929594))) (.lf 29840200 34709885)) (.spT (.spC (.spT (.lf 16038985 18661371) (.lf 18834771 21898597)) (.spT (.lf 16023352 18627811) (.lf 18816414 21861882))) (.lf 29811059 34620514))) (.spC (.spT (.spC (.spT (.lf 16015536 18589768) (.lf 18807235 21822261)) (.spT (.lf 15999926 18565422) (.lf 18788904 21794765))) (.lf 29672674 34516413)) (.spT (.spC (.spT (.lf 15992087 18594685) (.lf 18779699 21749088)) (.spT (.lf 16049787 18561152) (.lf 18761395 21712480))) (.lf 29723892 34317697)))) (.spC (.spC (.spT (.spC (.spT (.lf 16041897 18532073) (.lf 18752171 21681852)) (.spT (.lf 16026261 18498589) (.lf 18733894 21645298))) (.lf 29680322 34213761)) (.spT (.spC (.spT (.lf 16018428 18469286) (.lf 18724738 21614457)) (.spT (.lf 15937510 18443431) (.lf 18715608 21587068))) (.lf 29651352 34219435))) (.spC (.spT (.spC (.spT (.lf 15929698 18411369) (.lf 18706434 21553466)) (.spT (.lf 15914172 18377967) (.lf 18688202 21517001))) (.lf 29607931 34115768)) (.spT (.spC (.spT (.lf 15906375 18345773) (.lf 18679046 21483269)) (.spT (.lf 15963765 18312420) (.lf 18660840 21446858))) (.lf 29517504 33976975)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p0 c4_B9_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p2 c4_B9_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p4 c4_B9_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p6 c4_B9_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p8 c4_B9_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p10 c4_B9_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p12 c4_B9_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B9_sub_91_p14 c4_B9_sub_91_p15))))

private theorem c4_B9_sub_92_p0 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15965436 18282495) (.lf 18662793 21417261)) (.spT (.lf 15957637 18256675) (.lf 18653676 21389910))) (.lf 29536422 33842963)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p1 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15942061 18220376) (.lf 18635468 21350553)) (.spT (.lf 15934273 18194594) (.lf 18626364 21323241))) (.lf 29446213 33739854)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p2 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15926477 18168091) (.lf 18617252 21295207)) (.spT (.lf 15918697 18205927) (.lf 18608157 21258827))) (.lf 29417429 33663303)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p3 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15903166 18169283) (.lf 18590002 21219205)) (.spT (.lf 15895393 18143516) (.lf 18580916 21191947))) (.lf 29388729 33575235)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p4 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15887666 18115791) (.lf 18571883 21162741)) (.spT (.lf 15815119 18088560) (.lf 18571883 21135509))) (.lf 29360085 33440306)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p5 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15870861 18064243) (.lf 18552239 21107970)) (.spT (.lf 15790692 18029562) (.lf 18543198 21071806))) (.lf 29363877 33349463)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p6 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15782941 18002939) (.lf 18534095 21043689)) (.spT (.lf 15767558 17978806) (.lf 18516031 21016592))) (.lf 29335159 33273210)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p7 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15767535 17949761) (.lf 18516004 20987543)) (.spT (.lf 15752167 17916629) (.lf 18497958 20951450))) (.lf 29306525 33138865)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p8 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15744741 17882286) (.lf 18489237 20915676)) (.spT (.lf 15744741 17864265) (.lf 18489237 20897656))) (.lf 29264159 33049432)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p9 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15737053 17834847) (.lf 18480209 20866757)) (.spT (.lf 15729384 17809307) (.lf 18471203 20839739))) (.lf 29249870 32976575)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p10 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15721693 17782884) (.lf 18462171 20811834)) (.spT (.lf 15706369 17758844) (.lf 18444177 20784842))) (.lf 29221320 32900835)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p11 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15698704 17729491) (.lf 18435175 20754012)) (.spT (.lf 15698704 17702513) (.lf 18435175 20727034))) (.lf 29207058 32828121)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p12 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15691012 17675944) (.lf 18426143 20698983)) (.spT (.lf 15683362 17650466) (.lf 18417159 20672031))) (.lf 29178515 32752308)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p13 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15675697 17624079) (.lf 18408157 20644168)) (.spT (.lf 15675697 17597154) (.lf 18408157 20617242))) (.lf 29150034 32676752)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p14 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15668027 17579692) (.lf 18399151 20598303)) (.spT (.lf 15652756 17546768) (.lf 18381219 20562437))) (.lf 29121574 32601207)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_92_p15 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15660377 17523487) (.lf 18390168 20540624)) (.spT (.lf 15645114 17499542) (.lf 18372243 20513738))) (.lf 29107355 32528705)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_92 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15965436 18282495) (.lf 18662793 21417261)) (.spT (.lf 15957637 18256675) (.lf 18653676 21389910))) (.lf 29536422 33842963)) (.spT (.spC (.spT (.lf 15942061 18220376) (.lf 18635468 21350553)) (.spT (.lf 15934273 18194594) (.lf 18626364 21323241))) (.lf 29446213 33739854))) (.spC (.spT (.spC (.spT (.lf 15926477 18168091) (.lf 18617252 21295207)) (.spT (.lf 15918697 18205927) (.lf 18608157 21258827))) (.lf 29417429 33663303)) (.spT (.spC (.spT (.lf 15903166 18169283) (.lf 18590002 21219205)) (.spT (.lf 15895393 18143516) (.lf 18580916 21191947))) (.lf 29388729 33575235)))) (.spC (.spC (.spT (.spC (.spT (.lf 15887666 18115791) (.lf 18571883 21162741)) (.spT (.lf 15815119 18088560) (.lf 18571883 21135509))) (.lf 29360085 33440306)) (.spT (.spC (.spT (.lf 15870861 18064243) (.lf 18552239 21107970)) (.spT (.lf 15790692 18029562) (.lf 18543198 21071806))) (.lf 29363877 33349463))) (.spC (.spT (.spC (.spT (.lf 15782941 18002939) (.lf 18534095 21043689)) (.spT (.lf 15767558 17978806) (.lf 18516031 21016592))) (.lf 29335159 33273210)) (.spT (.spC (.spT (.lf 15767535 17949761) (.lf 18516004 20987543)) (.spT (.lf 15752167 17916629) (.lf 18497958 20951450))) (.lf 29306525 33138865))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15744741 17882286) (.lf 18489237 20915676)) (.spT (.lf 15744741 17864265) (.lf 18489237 20897656))) (.lf 29264159 33049432)) (.spT (.spC (.spT (.lf 15737053 17834847) (.lf 18480209 20866757)) (.spT (.lf 15729384 17809307) (.lf 18471203 20839739))) (.lf 29249870 32976575))) (.spC (.spT (.spC (.spT (.lf 15721693 17782884) (.lf 18462171 20811834)) (.spT (.lf 15706369 17758844) (.lf 18444177 20784842))) (.lf 29221320 32900835)) (.spT (.spC (.spT (.lf 15698704 17729491) (.lf 18435175 20754012)) (.spT (.lf 15698704 17702513) (.lf 18435175 20727034))) (.lf 29207058 32828121)))) (.spC (.spC (.spT (.spC (.spT (.lf 15691012 17675944) (.lf 18426143 20698983)) (.spT (.lf 15683362 17650466) (.lf 18417159 20672031))) (.lf 29178515 32752308)) (.spT (.spC (.spT (.lf 15675697 17624079) (.lf 18408157 20644168)) (.spT (.lf 15675697 17597154) (.lf 18408157 20617242))) (.lf 29150034 32676752))) (.spC (.spT (.spC (.spT (.lf 15668027 17579692) (.lf 18399151 20598303)) (.spT (.lf 15652756 17546768) (.lf 18381219 20562437))) (.lf 29121574 32601207)) (.spT (.spC (.spT (.lf 15660377 17523487) (.lf 18390168 20540624)) (.spT (.lf 15645114 17499542) (.lf 18372243 20513738))) (.lf 29107355 32528705)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p0 c4_B9_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p2 c4_B9_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p4 c4_B9_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p6 c4_B9_sub_92_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p8 c4_B9_sub_92_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p10 c4_B9_sub_92_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p12 c4_B9_sub_92_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B9_sub_92_p14 c4_B9_sub_92_p15))))

private theorem c4_B9_sub_93_p0 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41271125 48812487) (.lf 46853250 55401225)) (.spT (.lf 41190596 48619645) (.lf 46761829 55195528))) (.spC (.spT (.lf 41110224 48518289) (.lf 46670586 54990187)) (.spT (.lf 41050062 48345631) (.lf 46602288 54808058)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p1 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40989822 48172805) (.lf 46533900 54625748)) (.spT (.lf 41000551 48071810) (.lf 46443102 54421453))) (.spC (.spT (.lf 40940609 47899918) (.lf 46375203 54240278)) (.spT (.lf 40880666 47750770) (.lf 46307303 54081846)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p2 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40821012 47556583) (.lf 46239730 53878421)) (.spT (.lf 40761244 47385304) (.lf 46172029 53697886))) (.spC (.spT (.lf 40701652 47236960) (.lf 46104526 53540313)) (.spT (.lf 40661924 47063104) (.lf 46059524 53360305)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p3 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40602292 46892374) (.lf 45991977 53180340)) (.spT (.lf 40542874 46744531) (.lf 45924672 53023294))) (.spC (.spT (.lf 40483534 46574415) (.lf 45857454 52843989)) (.spT (.lf 40443999 46423798) (.lf 45812671 52687249)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p4 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40406559 46277213) (.lf 45770262 52534866)) (.spT (.lf 40347428 46130082) (.lf 45703281 52378577))) (.spC (.spT (.lf 40288373 45983113) (.lf 45636387 52222463)) (.spT (.lf 40159983 45922269) (.lf 45591821 52066479)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p5 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40120878 45795072) (.lf 45547427 51933299)) (.spT (.lf 40081736 45623314) (.lf 45502991 51755553))) (.spC (.spT (.lf 40042594 45496123) (.lf 45458554 51622374)) (.spT (.lf 40003528 45346876) (.lf 45414204 51467149)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p6 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39944890 45222102) (.lf 45347635 51333404)) (.spT (.lf 39925395 45092295) (.lf 45325504 51200614))) (.spC (.spT (.lf 39911166 44990694) (.lf 45259174 51045877)) (.spT (.lf 39847501 44905233) (.lf 45237075 50913282)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_93_p7 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39808540 44778393) (.lf 45192844 50780568)) (.spT (.lf 39813755 44651854) (.lf 45148710 50648167))) (.spC (.spT (.lf 39750265 44522485) (.lf 45126686 50515873)) (.spT (.lf 39711465 44396193) (.lf 45082639 50383731)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_93 :
    evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41271125 48812487) (.lf 46853250 55401225)) (.spT (.lf 41190596 48619645) (.lf 46761829 55195528))) (.spC (.spT (.lf 41110224 48518289) (.lf 46670586 54990187)) (.spT (.lf 41050062 48345631) (.lf 46602288 54808058)))) (.spC (.spC (.spT (.lf 40989822 48172805) (.lf 46533900 54625748)) (.spT (.lf 41000551 48071810) (.lf 46443102 54421453))) (.spC (.spT (.lf 40940609 47899918) (.lf 46375203 54240278)) (.spT (.lf 40880666 47750770) (.lf 46307303 54081846))))) (.spC (.spC (.spC (.spT (.lf 40821012 47556583) (.lf 46239730 53878421)) (.spT (.lf 40761244 47385304) (.lf 46172029 53697886))) (.spC (.spT (.lf 40701652 47236960) (.lf 46104526 53540313)) (.spT (.lf 40661924 47063104) (.lf 46059524 53360305)))) (.spC (.spC (.spT (.lf 40602292 46892374) (.lf 45991977 53180340)) (.spT (.lf 40542874 46744531) (.lf 45924672 53023294))) (.spC (.spT (.lf 40483534 46574415) (.lf 45857454 52843989)) (.spT (.lf 40443999 46423798) (.lf 45812671 52687249)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40406559 46277213) (.lf 45770262 52534866)) (.spT (.lf 40347428 46130082) (.lf 45703281 52378577))) (.spC (.spT (.lf 40288373 45983113) (.lf 45636387 52222463)) (.spT (.lf 40159983 45922269) (.lf 45591821 52066479)))) (.spC (.spC (.spT (.lf 40120878 45795072) (.lf 45547427 51933299)) (.spT (.lf 40081736 45623314) (.lf 45502991 51755553))) (.spC (.spT (.lf 40042594 45496123) (.lf 45458554 51622374)) (.spT (.lf 40003528 45346876) (.lf 45414204 51467149))))) (.spC (.spC (.spC (.spT (.lf 39944890 45222102) (.lf 45347635 51333404)) (.spT (.lf 39925395 45092295) (.lf 45325504 51200614))) (.spC (.spT (.lf 39911166 44990694) (.lf 45259174 51045877)) (.spT (.lf 39847501 44905233) (.lf 45237075 50913282)))) (.spC (.spC (.spT (.lf 39808540 44778393) (.lf 45192844 50780568)) (.spT (.lf 39813755 44651854) (.lf 45148710 50648167))) (.spC (.spT (.lf 39750265 44522485) (.lf 45126686 50515873)) (.spT (.lf 39711465 44396193) (.lf 45082639 50383731))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B9_sub_93_p0 c4_B9_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B9_sub_93_p2 c4_B9_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B9_sub_93_p4 c4_B9_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B9_sub_93_p6 c4_B9_sub_93_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16259776 19299222) (.lf 19094049 22581012)) (.spT (.lf 16259776 19262002) (.lf 19094049 22543792))) (.lf 30221435 35689161)) (.spT (.spC (.spT (.lf 16235996 19227418) (.lf 19066124 22504409)) (.spT (.lf 16228080 19191832) (.lf 19056828 22467224))) (.lf 30095798 35562585))) (.spC (.spT (.spC (.spT (.lf 16212233 19158336) (.lf 19038218 22430530)) (.spT (.lf 16196431 19115136) (.lf 19019662 22384141))) (.lf 30133068 35453962)) (.spT (.spC (.spT (.lf 16188507 19086027) (.lf 19010357 22353432)) (.spT (.lf 16172729 19042890) (.lf 18991829 22307110))) (.lf 30088971 35348540)))) (.spC (.spC (.spT (.spC (.spT (.lf 16156804 19015575) (.lf 18973128 22276581)) (.spT (.lf 16141057 18972522) (.lf 18954636 22230350))) (.lf 30030045 35227748)) (.spT (.spC (.spT (.lf 16133149 18934199) (.lf 18945349 22190431)) (.spT (.lf 16117424 18900443) (.lf 18926884 22153501))) (.lf 29986077 35122636))) (.spC (.spT (.spC (.spT (.lf 16109562 18871454) (.lf 18917651 22122925)) (.spT (.lf 16093861 18837746) (.lf 18899213 22086048))) (.lf 29942238 35017784)) (.spT (.spC (.spT (.lf 16085976 18793451) (.lf 18889953 22040161)) (.spT (.lf 16070297 18759793) (.lf 18871542 22003339))) (.lf 29898399 34817762))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16062487 18724375) (.lf 18862370 21966345)) (.spT (.lf 16046839 18690783) (.lf 18843995 21929594))) (.lf 29840200 34709885)) (.spT (.spC (.spT (.lf 16038985 18661371) (.lf 18834771 21898597)) (.spT (.lf 16023352 18627811) (.lf 18816414 21861882))) (.lf 29811059 34620514))) (.spC (.spT (.spC (.spT (.lf 16015536 18589768) (.lf 18807235 21822261)) (.spT (.lf 15999926 18565422) (.lf 18788904 21794765))) (.lf 29672674 34516413)) (.spT (.spC (.spT (.lf 15992087 18594685) (.lf 18779699 21749088)) (.spT (.lf 16049787 18561152) (.lf 18761395 21712480))) (.lf 29723892 34317697)))) (.spC (.spC (.spT (.spC (.spT (.lf 16041897 18532073) (.lf 18752171 21681852)) (.spT (.lf 16026261 18498589) (.lf 18733894 21645298))) (.lf 29680322 34213761)) (.spT (.spC (.spT (.lf 16018428 18469286) (.lf 18724738 21614457)) (.spT (.lf 15937510 18443431) (.lf 18715608 21587068))) (.lf 29651352 34219435))) (.spC (.spT (.spC (.spT (.lf 15929698 18411369) (.lf 18706434 21553466)) (.spT (.lf 15914172 18377967) (.lf 18688202 21517001))) (.lf 29607931 34115768)) (.spT (.spC (.spT (.lf 15906375 18345773) (.lf 18679046 21483269)) (.spT (.lf 15963765 18312420) (.lf 18660840 21446858))) (.lf 29517504 33976975)))))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15965436 18282495) (.lf 18662793 21417261)) (.spT (.lf 15957637 18256675) (.lf 18653676 21389910))) (.lf 29536422 33842963)) (.spT (.spC (.spT (.lf 15942061 18220376) (.lf 18635468 21350553)) (.spT (.lf 15934273 18194594) (.lf 18626364 21323241))) (.lf 29446213 33739854))) (.spC (.spT (.spC (.spT (.lf 15926477 18168091) (.lf 18617252 21295207)) (.spT (.lf 15918697 18205927) (.lf 18608157 21258827))) (.lf 29417429 33663303)) (.spT (.spC (.spT (.lf 15903166 18169283) (.lf 18590002 21219205)) (.spT (.lf 15895393 18143516) (.lf 18580916 21191947))) (.lf 29388729 33575235)))) (.spC (.spC (.spT (.spC (.spT (.lf 15887666 18115791) (.lf 18571883 21162741)) (.spT (.lf 15815119 18088560) (.lf 18571883 21135509))) (.lf 29360085 33440306)) (.spT (.spC (.spT (.lf 15870861 18064243) (.lf 18552239 21107970)) (.spT (.lf 15790692 18029562) (.lf 18543198 21071806))) (.lf 29363877 33349463))) (.spC (.spT (.spC (.spT (.lf 15782941 18002939) (.lf 18534095 21043689)) (.spT (.lf 15767558 17978806) (.lf 18516031 21016592))) (.lf 29335159 33273210)) (.spT (.spC (.spT (.lf 15767535 17949761) (.lf 18516004 20987543)) (.spT (.lf 15752167 17916629) (.lf 18497958 20951450))) (.lf 29306525 33138865))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15744741 17882286) (.lf 18489237 20915676)) (.spT (.lf 15744741 17864265) (.lf 18489237 20897656))) (.lf 29264159 33049432)) (.spT (.spC (.spT (.lf 15737053 17834847) (.lf 18480209 20866757)) (.spT (.lf 15729384 17809307) (.lf 18471203 20839739))) (.lf 29249870 32976575))) (.spC (.spT (.spC (.spT (.lf 15721693 17782884) (.lf 18462171 20811834)) (.spT (.lf 15706369 17758844) (.lf 18444177 20784842))) (.lf 29221320 32900835)) (.spT (.spC (.spT (.lf 15698704 17729491) (.lf 18435175 20754012)) (.spT (.lf 15698704 17702513) (.lf 18435175 20727034))) (.lf 29207058 32828121)))) (.spC (.spC (.spT (.spC (.spT (.lf 15691012 17675944) (.lf 18426143 20698983)) (.spT (.lf 15683362 17650466) (.lf 18417159 20672031))) (.lf 29178515 32752308)) (.spT (.spC (.spT (.lf 15675697 17624079) (.lf 18408157 20644168)) (.spT (.lf 15675697 17597154) (.lf 18408157 20617242))) (.lf 29150034 32676752))) (.spC (.spT (.spC (.spT (.lf 15668027 17579692) (.lf 18399151 20598303)) (.spT (.lf 15652756 17546768) (.lf 18381219 20562437))) (.lf 29121574 32601207)) (.spT (.spC (.spT (.lf 15660377 17523487) (.lf 18390168 20540624)) (.spT (.lf 15645114 17499542) (.lf 18372243 20513738))) (.lf 29107355 32528705)))))) = true) ∧
    (evalC4Tree fn4_B9_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41271125 48812487) (.lf 46853250 55401225)) (.spT (.lf 41190596 48619645) (.lf 46761829 55195528))) (.spC (.spT (.lf 41110224 48518289) (.lf 46670586 54990187)) (.spT (.lf 41050062 48345631) (.lf 46602288 54808058)))) (.spC (.spC (.spT (.lf 40989822 48172805) (.lf 46533900 54625748)) (.spT (.lf 41000551 48071810) (.lf 46443102 54421453))) (.spC (.spT (.lf 40940609 47899918) (.lf 46375203 54240278)) (.spT (.lf 40880666 47750770) (.lf 46307303 54081846))))) (.spC (.spC (.spC (.spT (.lf 40821012 47556583) (.lf 46239730 53878421)) (.spT (.lf 40761244 47385304) (.lf 46172029 53697886))) (.spC (.spT (.lf 40701652 47236960) (.lf 46104526 53540313)) (.spT (.lf 40661924 47063104) (.lf 46059524 53360305)))) (.spC (.spC (.spT (.lf 40602292 46892374) (.lf 45991977 53180340)) (.spT (.lf 40542874 46744531) (.lf 45924672 53023294))) (.spC (.spT (.lf 40483534 46574415) (.lf 45857454 52843989)) (.spT (.lf 40443999 46423798) (.lf 45812671 52687249)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40406559 46277213) (.lf 45770262 52534866)) (.spT (.lf 40347428 46130082) (.lf 45703281 52378577))) (.spC (.spT (.lf 40288373 45983113) (.lf 45636387 52222463)) (.spT (.lf 40159983 45922269) (.lf 45591821 52066479)))) (.spC (.spC (.spT (.lf 40120878 45795072) (.lf 45547427 51933299)) (.spT (.lf 40081736 45623314) (.lf 45502991 51755553))) (.spC (.spT (.lf 40042594 45496123) (.lf 45458554 51622374)) (.spT (.lf 40003528 45346876) (.lf 45414204 51467149))))) (.spC (.spC (.spC (.spT (.lf 39944890 45222102) (.lf 45347635 51333404)) (.spT (.lf 39925395 45092295) (.lf 45325504 51200614))) (.spC (.spT (.lf 39911166 44990694) (.lf 45259174 51045877)) (.spT (.lf 39847501 44905233) (.lf 45237075 50913282)))) (.spC (.spC (.spT (.lf 39808540 44778393) (.lf 45192844 50780568)) (.spT (.lf 39813755 44651854) (.lf 45148710 50648167))) (.spC (.spT (.lf 39750265 44522485) (.lf 45126686 50515873)) (.spT (.lf 39711465 44396193) (.lf 45082639 50383731))))))) = true) :=
  ⟨c4_B9_sub_91, c4_B9_sub_92, c4_B9_sub_93⟩
