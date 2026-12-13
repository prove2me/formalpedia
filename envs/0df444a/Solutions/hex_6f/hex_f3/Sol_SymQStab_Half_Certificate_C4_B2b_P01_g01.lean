-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:41.955909+00:00
-- url     : https://prove2.me/submissions/995d3d14-6451-47f7-b9b4-4c1d9dee9fab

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_27_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 17061500 17061500) (.lf 17506033 21164679)) (.spT (.lf 17011988 17011988) (.lf 17471875 21113442))) (.spT (.lf 16938433 16938433) (.lf 17386878 21011433))) (.lf 21649278 26187558)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16841668 16841668) (.lf 17310570 20916526)) (.spT (.lf 16746367 16746367) (.lf 17243017 20815195))) (.lf 21491177 25987297)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16652497 16652497) (.lf 17167693 20715918)) (.spT (.lf 16560025 16560025) (.lf 17067101 20615326))) (.lf 21334608 25799067)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16468921 16468921) (.lf 17001048 20509283)) (.spT (.lf 16379155 16379155) (.lf 16918197 20409862))) (.lf 21189192 25591330)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16290696 16290696) (.lf 16843842 20314288)) (.spT (.lf 16203518 16203518) (.lf 16753680 20215930))) (.lf 21065369 25416058)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16117591 16117591) (.lf 16696544 20134219)) (.spT (.lf 16032889 16032889) (.lf 16631450 20036579))) (.lf 20911682 25231633)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15949386 15949386) (.lf 16550595 19943035)) (.spT (.lf 15867057 15867057) (.lf 16477827 19854097))) (.lf 20779520 25048660)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15785876 15785876) (.lf 16413145 19759285)) (.spT (.lf 15705821 15705821) (.lf 16349219 19679377))) (.lf 20637888 24886794)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p8 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15626868 15626868) (.lf 16271572 19584869)) (.spT (.lf 15548994 15548994) (.lf 16208320 19505804))) (.lf 27440992 27440992)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p9 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15472177 15472177) (.lf 16145068 19421460)) (.spT (.lf 15396396 15396396) (.lf 16082186 19342857))) (.lf 27308241 27308241)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p10 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15321629 15321629) (.lf 16019486 19261250)) (.spT (.lf 15247858 15247858) (.lf 15956971 19183106))) (.lf 27179470 27179470)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p11 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15175061 15175061) (.lf 15894821 19102277)) (.spT (.lf 15103220 15103220) (.lf 15832671 19024589))) (.lf 27054517 27054517)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p12 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15032316 15032316) (.lf 15775494 18943410)) (.spT (.lf 14962330 14962330) (.lf 15706605 18851559))) (.lf 26933232 26933232)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p13 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14893246 14893246) (.lf 15645282 18786893)) (.spT (.lf 14825045 14825045) (.lf 15599624 18710797))) (.lf 26815469 26815469)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p14 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14757712 14757712) (.lf 15539028 18649415)) (.spT (.lf 14691228 14691228) (.lf 15486071 18573762))) (.lf 26701093 26701093)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_27_p15 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14625580 14625580) (.lf 15425659 18499881)) (.spT (.lf 14560750 14560750) (.lf 15372961 18432126))) (.lf 26589974 26589974)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_27 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17061500 17061500) (.lf 17506033 21164679)) (.spT (.lf 17011988 17011988) (.lf 17471875 21113442))) (.spT (.lf 16938433 16938433) (.lf 17386878 21011433))) (.lf 21649278 26187558)) (.spT (.spC (.spT (.lf 16841668 16841668) (.lf 17310570 20916526)) (.spT (.lf 16746367 16746367) (.lf 17243017 20815195))) (.lf 21491177 25987297))) (.spC (.spT (.spC (.spT (.lf 16652497 16652497) (.lf 17167693 20715918)) (.spT (.lf 16560025 16560025) (.lf 17067101 20615326))) (.lf 21334608 25799067)) (.spT (.spC (.spT (.lf 16468921 16468921) (.lf 17001048 20509283)) (.spT (.lf 16379155 16379155) (.lf 16918197 20409862))) (.lf 21189192 25591330)))) (.spC (.spC (.spT (.spC (.spT (.lf 16290696 16290696) (.lf 16843842 20314288)) (.spT (.lf 16203518 16203518) (.lf 16753680 20215930))) (.lf 21065369 25416058)) (.spT (.spC (.spT (.lf 16117591 16117591) (.lf 16696544 20134219)) (.spT (.lf 16032889 16032889) (.lf 16631450 20036579))) (.lf 20911682 25231633))) (.spC (.spT (.spC (.spT (.lf 15949386 15949386) (.lf 16550595 19943035)) (.spT (.lf 15867057 15867057) (.lf 16477827 19854097))) (.lf 20779520 25048660)) (.spT (.spC (.spT (.lf 15785876 15785876) (.lf 16413145 19759285)) (.spT (.lf 15705821 15705821) (.lf 16349219 19679377))) (.lf 20637888 24886794))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15626868 15626868) (.lf 16271572 19584869)) (.spT (.lf 15548994 15548994) (.lf 16208320 19505804))) (.lf 27440992 27440992)) (.spT (.spC (.spT (.lf 15472177 15472177) (.lf 16145068 19421460)) (.spT (.lf 15396396 15396396) (.lf 16082186 19342857))) (.lf 27308241 27308241))) (.spC (.spT (.spC (.spT (.lf 15321629 15321629) (.lf 16019486 19261250)) (.spT (.lf 15247858 15247858) (.lf 15956971 19183106))) (.lf 27179470 27179470)) (.spT (.spC (.spT (.lf 15175061 15175061) (.lf 15894821 19102277)) (.spT (.lf 15103220 15103220) (.lf 15832671 19024589))) (.lf 27054517 27054517)))) (.spC (.spC (.spT (.spC (.spT (.lf 15032316 15032316) (.lf 15775494 18943410)) (.spT (.lf 14962330 14962330) (.lf 15706605 18851559))) (.lf 26933232 26933232)) (.spT (.spC (.spT (.lf 14893246 14893246) (.lf 15645282 18786893)) (.spT (.lf 14825045 14825045) (.lf 15599624 18710797))) (.lf 26815469 26815469))) (.spC (.spT (.spC (.spT (.lf 14757712 14757712) (.lf 15539028 18649415)) (.spT (.lf 14691228 14691228) (.lf 15486071 18573762))) (.lf 26701093 26701093)) (.spT (.spC (.spT (.lf 14625580 14625580) (.lf 15425659 18499881)) (.spT (.lf 14560750 14560750) (.lf 15372961 18432126))) (.lf 26589974 26589974)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p0 c4_B2b_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p2 c4_B2b_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p4 c4_B2b_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p6 c4_B2b_sub_27_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p8 c4_B2b_sub_27_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p10 c4_B2b_sub_27_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p12 c4_B2b_sub_27_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B2b_sub_27_p14 c4_B2b_sub_27_p15))))

private theorem c4_B2b_sub_28_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14496723 14496723) (.lf 15313717 18362088)) (.spT (.lf 14433486 14433486) (.lf 15261528 18287533))) (.lf 26481989 26481989)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14371022 14371022) (.lf 15203827 18226227)) (.spT (.lf 14309319 14309319) (.lf 15159110 18151699))) (.lf 26377020 26377020)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14248362 14248362) (.lf 15096166 18079024)) (.spT (.lf 14188139 14188139) (.lf 15052111 18020284))) (.lf 26274958 26274958)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14128635 14128635) (.lf 15000681 17964113)) (.spT (.lf 14069838 14069838) (.lf 14956820 17898320))) (.lf 26175695 26175695)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14011736 14011736) (.lf 14906075 17833022)) (.spT (.lf 13954316 13954316) (.lf 14855152 17774824))) (.lf 26079132 26079132)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13897566 13897566) (.lf 14805427 17698167)) (.spT (.lf 13841475 13841475) (.lf 14762430 17640837))) (.lf 25985171 25985171)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13786032 13786032) (.lf 14710562 17581730)) (.spT (.lf 13731225 13731225) (.lf 14667296 17524042))) (.lf 23420357 28067194)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13677043 13677043) (.lf 14633144 17466360)) (.spT (.lf 13623476 13623476) (.lf 14576317 17409532))) (.lf 23454782 28069373)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p8 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13570514 13570514) (.lf 14535151 17358391)) (.spT (.lf 13518146 13518146) (.lf 14485615 17301779))) (.lf 23365768 27949470)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p9 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13466362 13466362) (.lf 14436190 17240033)) (.spT (.lf 13415153 13415153) (.lf 14393896 17183641))) (.lf 23274674 27818018)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p10 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13364510 13364510) (.lf 14358796 17136604)) (.spT (.lf 13314422 13314422) (.lf 14316708 17080488))) (.lf 23161204 27691077)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p11 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13264881 13264881) (.lf 14264600 17025294)) (.spT (.lf 13215878 13215878) (.lf 14229842 16969682))) (.lf 23070907 27642928)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p12 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13167405 13167405) (.lf 14191010 16922692)) (.spT (.lf 13119452 13119452) (.lf 14149677 16867581))) (.lf 23126049 27603093)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p13 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13072012 13072012) (.lf 14108291 16820840)) (.spT (.lf 11841657 14100884) (.lf 14067119 16765944))) (.lf 23035977 27473366)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p14 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11785366 14031138) (.lf 14032808 16717105)) (.spT (.lf 11756664 13989832) (.lf 13998632 16669258))) (.lf 22946211 27362297)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_28_p15 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11722265 13948947) (.lf 13957674 16620533)) (.spT (.lf 11687956 13909106) (.lf 13916822 16572873))) (.lf 22856752 27251458)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_28 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14496723 14496723) (.lf 15313717 18362088)) (.spT (.lf 14433486 14433486) (.lf 15261528 18287533))) (.lf 26481989 26481989)) (.spT (.spC (.spT (.lf 14371022 14371022) (.lf 15203827 18226227)) (.spT (.lf 14309319 14309319) (.lf 15159110 18151699))) (.lf 26377020 26377020))) (.spC (.spT (.spC (.spT (.lf 14248362 14248362) (.lf 15096166 18079024)) (.spT (.lf 14188139 14188139) (.lf 15052111 18020284))) (.lf 26274958 26274958)) (.spT (.spC (.spT (.lf 14128635 14128635) (.lf 15000681 17964113)) (.spT (.lf 14069838 14069838) (.lf 14956820 17898320))) (.lf 26175695 26175695)))) (.spC (.spC (.spT (.spC (.spT (.lf 14011736 14011736) (.lf 14906075 17833022)) (.spT (.lf 13954316 13954316) (.lf 14855152 17774824))) (.lf 26079132 26079132)) (.spT (.spC (.spT (.lf 13897566 13897566) (.lf 14805427 17698167)) (.spT (.lf 13841475 13841475) (.lf 14762430 17640837))) (.lf 25985171 25985171))) (.spC (.spT (.spC (.spT (.lf 13786032 13786032) (.lf 14710562 17581730)) (.spT (.lf 13731225 13731225) (.lf 14667296 17524042))) (.lf 23420357 28067194)) (.spT (.spC (.spT (.lf 13677043 13677043) (.lf 14633144 17466360)) (.spT (.lf 13623476 13623476) (.lf 14576317 17409532))) (.lf 23454782 28069373))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13570514 13570514) (.lf 14535151 17358391)) (.spT (.lf 13518146 13518146) (.lf 14485615 17301779))) (.lf 23365768 27949470)) (.spT (.spC (.spT (.lf 13466362 13466362) (.lf 14436190 17240033)) (.spT (.lf 13415153 13415153) (.lf 14393896 17183641))) (.lf 23274674 27818018))) (.spC (.spT (.spC (.spT (.lf 13364510 13364510) (.lf 14358796 17136604)) (.spT (.lf 13314422 13314422) (.lf 14316708 17080488))) (.lf 23161204 27691077)) (.spT (.spC (.spT (.lf 13264881 13264881) (.lf 14264600 17025294)) (.spT (.lf 13215878 13215878) (.lf 14229842 16969682))) (.lf 23070907 27642928)))) (.spC (.spC (.spT (.spC (.spT (.lf 13167405 13167405) (.lf 14191010 16922692)) (.spT (.lf 13119452 13119452) (.lf 14149677 16867581))) (.lf 23126049 27603093)) (.spT (.spC (.spT (.lf 13072012 13072012) (.lf 14108291 16820840)) (.spT (.lf 11841657 14100884) (.lf 14067119 16765944))) (.lf 23035977 27473366))) (.spC (.spT (.spC (.spT (.lf 11785366 14031138) (.lf 14032808 16717105)) (.spT (.lf 11756664 13989832) (.lf 13998632 16669258))) (.lf 22946211 27362297)) (.spT (.spC (.spT (.lf 11722265 13948947) (.lf 13957674 16620533)) (.spT (.lf 11687956 13909106) (.lf 13916822 16572873))) (.lf 22856752 27251458)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p0 c4_B2b_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p2 c4_B2b_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p4 c4_B2b_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p6 c4_B2b_sub_28_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p8 c4_B2b_sub_28_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p10 c4_B2b_sub_28_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p12 c4_B2b_sub_28_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B2b_sub_28_p14 c4_B2b_sub_28_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17061500 17061500) (.lf 17506033 21164679)) (.spT (.lf 17011988 17011988) (.lf 17471875 21113442))) (.spT (.lf 16938433 16938433) (.lf 17386878 21011433))) (.lf 21649278 26187558)) (.spT (.spC (.spT (.lf 16841668 16841668) (.lf 17310570 20916526)) (.spT (.lf 16746367 16746367) (.lf 17243017 20815195))) (.lf 21491177 25987297))) (.spC (.spT (.spC (.spT (.lf 16652497 16652497) (.lf 17167693 20715918)) (.spT (.lf 16560025 16560025) (.lf 17067101 20615326))) (.lf 21334608 25799067)) (.spT (.spC (.spT (.lf 16468921 16468921) (.lf 17001048 20509283)) (.spT (.lf 16379155 16379155) (.lf 16918197 20409862))) (.lf 21189192 25591330)))) (.spC (.spC (.spT (.spC (.spT (.lf 16290696 16290696) (.lf 16843842 20314288)) (.spT (.lf 16203518 16203518) (.lf 16753680 20215930))) (.lf 21065369 25416058)) (.spT (.spC (.spT (.lf 16117591 16117591) (.lf 16696544 20134219)) (.spT (.lf 16032889 16032889) (.lf 16631450 20036579))) (.lf 20911682 25231633))) (.spC (.spT (.spC (.spT (.lf 15949386 15949386) (.lf 16550595 19943035)) (.spT (.lf 15867057 15867057) (.lf 16477827 19854097))) (.lf 20779520 25048660)) (.spT (.spC (.spT (.lf 15785876 15785876) (.lf 16413145 19759285)) (.spT (.lf 15705821 15705821) (.lf 16349219 19679377))) (.lf 20637888 24886794))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15626868 15626868) (.lf 16271572 19584869)) (.spT (.lf 15548994 15548994) (.lf 16208320 19505804))) (.lf 27440992 27440992)) (.spT (.spC (.spT (.lf 15472177 15472177) (.lf 16145068 19421460)) (.spT (.lf 15396396 15396396) (.lf 16082186 19342857))) (.lf 27308241 27308241))) (.spC (.spT (.spC (.spT (.lf 15321629 15321629) (.lf 16019486 19261250)) (.spT (.lf 15247858 15247858) (.lf 15956971 19183106))) (.lf 27179470 27179470)) (.spT (.spC (.spT (.lf 15175061 15175061) (.lf 15894821 19102277)) (.spT (.lf 15103220 15103220) (.lf 15832671 19024589))) (.lf 27054517 27054517)))) (.spC (.spC (.spT (.spC (.spT (.lf 15032316 15032316) (.lf 15775494 18943410)) (.spT (.lf 14962330 14962330) (.lf 15706605 18851559))) (.lf 26933232 26933232)) (.spT (.spC (.spT (.lf 14893246 14893246) (.lf 15645282 18786893)) (.spT (.lf 14825045 14825045) (.lf 15599624 18710797))) (.lf 26815469 26815469))) (.spC (.spT (.spC (.spT (.lf 14757712 14757712) (.lf 15539028 18649415)) (.spT (.lf 14691228 14691228) (.lf 15486071 18573762))) (.lf 26701093 26701093)) (.spT (.spC (.spT (.lf 14625580 14625580) (.lf 15425659 18499881)) (.spT (.lf 14560750 14560750) (.lf 15372961 18432126))) (.lf 26589974 26589974)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14496723 14496723) (.lf 15313717 18362088)) (.spT (.lf 14433486 14433486) (.lf 15261528 18287533))) (.lf 26481989 26481989)) (.spT (.spC (.spT (.lf 14371022 14371022) (.lf 15203827 18226227)) (.spT (.lf 14309319 14309319) (.lf 15159110 18151699))) (.lf 26377020 26377020))) (.spC (.spT (.spC (.spT (.lf 14248362 14248362) (.lf 15096166 18079024)) (.spT (.lf 14188139 14188139) (.lf 15052111 18020284))) (.lf 26274958 26274958)) (.spT (.spC (.spT (.lf 14128635 14128635) (.lf 15000681 17964113)) (.spT (.lf 14069838 14069838) (.lf 14956820 17898320))) (.lf 26175695 26175695)))) (.spC (.spC (.spT (.spC (.spT (.lf 14011736 14011736) (.lf 14906075 17833022)) (.spT (.lf 13954316 13954316) (.lf 14855152 17774824))) (.lf 26079132 26079132)) (.spT (.spC (.spT (.lf 13897566 13897566) (.lf 14805427 17698167)) (.spT (.lf 13841475 13841475) (.lf 14762430 17640837))) (.lf 25985171 25985171))) (.spC (.spT (.spC (.spT (.lf 13786032 13786032) (.lf 14710562 17581730)) (.spT (.lf 13731225 13731225) (.lf 14667296 17524042))) (.lf 23420357 28067194)) (.spT (.spC (.spT (.lf 13677043 13677043) (.lf 14633144 17466360)) (.spT (.lf 13623476 13623476) (.lf 14576317 17409532))) (.lf 23454782 28069373))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13570514 13570514) (.lf 14535151 17358391)) (.spT (.lf 13518146 13518146) (.lf 14485615 17301779))) (.lf 23365768 27949470)) (.spT (.spC (.spT (.lf 13466362 13466362) (.lf 14436190 17240033)) (.spT (.lf 13415153 13415153) (.lf 14393896 17183641))) (.lf 23274674 27818018))) (.spC (.spT (.spC (.spT (.lf 13364510 13364510) (.lf 14358796 17136604)) (.spT (.lf 13314422 13314422) (.lf 14316708 17080488))) (.lf 23161204 27691077)) (.spT (.spC (.spT (.lf 13264881 13264881) (.lf 14264600 17025294)) (.spT (.lf 13215878 13215878) (.lf 14229842 16969682))) (.lf 23070907 27642928)))) (.spC (.spC (.spT (.spC (.spT (.lf 13167405 13167405) (.lf 14191010 16922692)) (.spT (.lf 13119452 13119452) (.lf 14149677 16867581))) (.lf 23126049 27603093)) (.spT (.spC (.spT (.lf 13072012 13072012) (.lf 14108291 16820840)) (.spT (.lf 11841657 14100884) (.lf 14067119 16765944))) (.lf 23035977 27473366))) (.spC (.spT (.spC (.spT (.lf 11785366 14031138) (.lf 14032808 16717105)) (.spT (.lf 11756664 13989832) (.lf 13998632 16669258))) (.lf 22946211 27362297)) (.spT (.spC (.spT (.lf 11722265 13948947) (.lf 13957674 16620533)) (.spT (.lf 11687956 13909106) (.lf 13916822 16572873))) (.lf 22856752 27251458)))))) = true) :=
  ⟨c4_B2b_sub_27, c4_B2b_sub_28⟩
