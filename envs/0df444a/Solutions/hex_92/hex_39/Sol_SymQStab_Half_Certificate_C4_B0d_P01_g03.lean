-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:53.649589+00:00
-- url     : https://prove2.me/submissions/bbc41891-7d5d-4119-a481-3ea3458073d5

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_35_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16350619 16350619) (.lf 18084919 19081003)) (.spT (.lf 16303170 16303170) (.lf 18049632 19045716))) (.spT (.lf 16232680 16232680) (.lf 17979399 18957908))) (.lf 27474287 27474287)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16139947 16139947) (.lf 17883121 18860381)) (.spT (.lf 16048616 16048616) (.lf 17795886 18773146))) (.lf 27309843 27309843)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15958657 15958657) (.lf 17718038 18686398)) (.spT (.lf 15870039 15870039) (.lf 17631439 18599800))) (.lf 27150815 27150815)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15782731 15782731) (.lf 17554656 18505118)) (.spT (.lf 15696704 15696704) (.lf 17469107 18428124))) (.lf 26996957 26996957)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15611932 15611932) (.lf 17384116 18334452)) (.spT (.lf 15528385 15528385) (.lf 17316143 18249485))) (.lf 26848040 26848040)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15446038 15446038) (.lf 17240236 18170942)) (.spT (.lf 15364866 15364866) (.lf 17173022 18086925))) (.lf 26703849 26703849)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15284842 15284842) (.lf 17088667 18010590)) (.spT (.lf 15205943 15205943) (.lf 17013936 17927554))) (.lf 25885420 27309972)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15128145 15128145) (.lf 16939309 17846319)) (.spT (.lf 15051426 15051426) (.lf 16865050 17772060))) (.lf 25721668 27144630)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14975762 14975762) (.lf 16800140 17699237)) (.spT (.lf 14901133 14901133) (.lf 16734897 17617683))) (.lf 25632205 26959904)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14827516 14827516) (.lf 16653343 17541424)) (.spT (.lf 14754892 14754892) (.lf 16588481 17476562))) (.spC (.lf 25482455 26798883) (.lf 25482455 26798883))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14683241 14683241) (.lf 16523806 17398815)) (.spT (.lf 14612543 14612543) (.lf 16459323 17334331))) (.spC (.lf 25333577 26781751) (.lf 25333577 26781751))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14542780 14542780) (.lf 16379190 17255637)) (.spT (.lf 14473932 14473932) (.lf 16315084 17191531))) (.spC (.lf 25185572 26631836) (.lf 25185572 26631836))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p12 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14405982 14405982) (.lf 16267832 17119517)) (.spT (.lf 14338913 14338913) (.lf 16204099 17055784))) (.spC (.lf 25038840 26472956) (.lf 25038840 26472956))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p13 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14272707 14272707) (.lf 16138223 16982620)) (.spT (.lf 14207348 14207348) (.lf 16075489 16919886))) (.spC (.lf 24972998 26395172) (.lf 24972998 26395172))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p14 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14142820 14142820) (.lf 16012602 16858461)) (.spT (.lf 14079107 14079107) (.lf 15950236 16780503))) (.spC (.lf 24906690 26247116) (.lf 24882367 26234954))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_35_p15 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14016193 14016193) (.lf 15895779 16722963)) (.spT (.lf 13954064 13954064) (.lf 18554812 18554812))) (.spC (.lf 24825033 26144373) (.spT (.lf 23155559 23155559) (.lf 24776546 26120130)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_35 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16350619 16350619) (.lf 18084919 19081003)) (.spT (.lf 16303170 16303170) (.lf 18049632 19045716))) (.spT (.lf 16232680 16232680) (.lf 17979399 18957908))) (.lf 27474287 27474287)) (.spT (.spC (.spT (.lf 16139947 16139947) (.lf 17883121 18860381)) (.spT (.lf 16048616 16048616) (.lf 17795886 18773146))) (.lf 27309843 27309843))) (.spC (.spT (.spC (.spT (.lf 15958657 15958657) (.lf 17718038 18686398)) (.spT (.lf 15870039 15870039) (.lf 17631439 18599800))) (.lf 27150815 27150815)) (.spT (.spC (.spT (.lf 15782731 15782731) (.lf 17554656 18505118)) (.spT (.lf 15696704 15696704) (.lf 17469107 18428124))) (.lf 26996957 26996957)))) (.spC (.spC (.spT (.spC (.spT (.lf 15611932 15611932) (.lf 17384116 18334452)) (.spT (.lf 15528385 15528385) (.lf 17316143 18249485))) (.lf 26848040 26848040)) (.spT (.spC (.spT (.lf 15446038 15446038) (.lf 17240236 18170942)) (.spT (.lf 15364866 15364866) (.lf 17173022 18086925))) (.lf 26703849 26703849))) (.spC (.spT (.spC (.spT (.lf 15284842 15284842) (.lf 17088667 18010590)) (.spT (.lf 15205943 15205943) (.lf 17013936 17927554))) (.lf 25885420 27309972)) (.spT (.spC (.spT (.lf 15128145 15128145) (.lf 16939309 17846319)) (.spT (.lf 15051426 15051426) (.lf 16865050 17772060))) (.lf 25721668 27144630))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14975762 14975762) (.lf 16800140 17699237)) (.spT (.lf 14901133 14901133) (.lf 16734897 17617683))) (.lf 25632205 26959904)) (.spT (.spC (.spT (.lf 14827516 14827516) (.lf 16653343 17541424)) (.spT (.lf 14754892 14754892) (.lf 16588481 17476562))) (.spC (.lf 25482455 26798883) (.lf 25482455 26798883)))) (.spC (.spT (.spC (.spT (.lf 14683241 14683241) (.lf 16523806 17398815)) (.spT (.lf 14612543 14612543) (.lf 16459323 17334331))) (.spC (.lf 25333577 26781751) (.lf 25333577 26781751))) (.spT (.spC (.spT (.lf 14542780 14542780) (.lf 16379190 17255637)) (.spT (.lf 14473932 14473932) (.lf 16315084 17191531))) (.spC (.lf 25185572 26631836) (.lf 25185572 26631836))))) (.spC (.spC (.spT (.spC (.spT (.lf 14405982 14405982) (.lf 16267832 17119517)) (.spT (.lf 14338913 14338913) (.lf 16204099 17055784))) (.spC (.lf 25038840 26472956) (.lf 25038840 26472956))) (.spT (.spC (.spT (.lf 14272707 14272707) (.lf 16138223 16982620)) (.spT (.lf 14207348 14207348) (.lf 16075489 16919886))) (.spC (.lf 24972998 26395172) (.lf 24972998 26395172)))) (.spC (.spT (.spC (.spT (.lf 14142820 14142820) (.lf 16012602 16858461)) (.spT (.lf 14079107 14079107) (.lf 15950236 16780503))) (.spC (.lf 24906690 26247116) (.lf 24882367 26234954))) (.spT (.spC (.spT (.lf 14016193 14016193) (.lf 15895779 16722963)) (.spT (.lf 13954064 13954064) (.lf 18554812 18554812))) (.spC (.lf 24825033 26144373) (.spT (.lf 23155559 23155559) (.lf 24776546 26120130)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p0 c4_B0d_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p2 c4_B0d_sub_35_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p4 c4_B0d_sub_35_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p6 c4_B0d_sub_35_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p8 c4_B0d_sub_35_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p10 c4_B0d_sub_35_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p12 c4_B0d_sub_35_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B0d_sub_35_p14 c4_B0d_sub_35_p15))))

private theorem c4_B0d_sub_36_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13892706 13892706) (.lf 18497300 18497300)) (.spT (.lf 13832103 13832103) (.lf 18440534 18440534))) (.spC (.spT (.lf 23101894 23101894) (.lf 24734424 26074211)) (.spT (.lf 23048965 23048965) (.lf 24686115 26013824)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13772242 13772242) (.lf 18384499 18384499)) (.spT (.lf 13713110 13713110) (.lf 18329183 18329183))) (.spC (.spT (.lf 22996756 22996756) (.lf 24637923 25956720)) (.spT (.lf 22945255 22945255) (.lf 24589849 25920664)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13654693 13654693) (.lf 18274571 18274571)) (.spT (.lf 13596979 13596979) (.lf 18220652 18220652))) (.spC (.spT (.lf 22894449 22894449) (.lf 24524383 25859721)) (.spT (.lf 22844325 22844325) (.lf 24500387 25811728)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13539954 13539954) (.lf 18167412 18167412)) (.spT (.lf 13164920 13847819) (.lf 18114840 18114840))) (.spC (.spT (.lf 22794870 22794870) (.lf 24452744 25767762)) (.spT (.lf 22746073 22746073) (.lf 24404985 25708063)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13066420 13738428) (.lf 18062924 18062924)) (.spT (.lf 13028139 13685514) (.lf 18011652 18011652))) (.spC (.spT (.lf 22697922 22697922) (.lf 24357260 25652863)) (.spT (.lf 22650405 22650405) (.lf 24309734 25617218)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 12977347 13648818) (.lf 17961012 17961012)) (.spT (.spC (.lf 12926555 13598492) (.lf 12926555 13598492)) (.lf 17910994 17910994))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22603511 22603511) (.lf 24274031 25574561)) (.spT (.lf 22557229 22557229) (.lf 24238560 25515442))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12871985 13525904) (.lf 12871985 13525904)) (.lf 17861587 17861587)) (.spT (.spC (.lf 12827838 13482163) (.lf 12821574 13469636)) (.lf 17812780 17812780))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22511547 22511547) (.lf 24179544 25483138)) (.spT (.lf 22466457 22466457) (.lf 24144228 25436050))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12752705 13408358) (.lf 12752705 13408358)) (.lf 17764562 17764562)) (.spT (.spC (.lf 12715325 13363974) (.spT (.lf 11877599 11877599) (.lf 12721534 13363974))) (.lf 17716925 17716925))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_36_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22421947 22421947) (.lf 24103199 25381834)) (.spT (.lf 22378007 22378007) (.lf 24067943 25346578))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_36 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13892706 13892706) (.lf 18497300 18497300)) (.spT (.lf 13832103 13832103) (.lf 18440534 18440534))) (.spC (.spT (.lf 23101894 23101894) (.lf 24734424 26074211)) (.spT (.lf 23048965 23048965) (.lf 24686115 26013824)))) (.spT (.spC (.spT (.lf 13772242 13772242) (.lf 18384499 18384499)) (.spT (.lf 13713110 13713110) (.lf 18329183 18329183))) (.spC (.spT (.lf 22996756 22996756) (.lf 24637923 25956720)) (.spT (.lf 22945255 22945255) (.lf 24589849 25920664))))) (.spC (.spT (.spC (.spT (.lf 13654693 13654693) (.lf 18274571 18274571)) (.spT (.lf 13596979 13596979) (.lf 18220652 18220652))) (.spC (.spT (.lf 22894449 22894449) (.lf 24524383 25859721)) (.spT (.lf 22844325 22844325) (.lf 24500387 25811728)))) (.spT (.spC (.spT (.lf 13539954 13539954) (.lf 18167412 18167412)) (.spT (.lf 13164920 13847819) (.lf 18114840 18114840))) (.spC (.spT (.lf 22794870 22794870) (.lf 24452744 25767762)) (.spT (.lf 22746073 22746073) (.lf 24404985 25708063)))))) (.spC (.spC (.spT (.spC (.spT (.lf 13066420 13738428) (.lf 18062924 18062924)) (.spT (.lf 13028139 13685514) (.lf 18011652 18011652))) (.spC (.spT (.lf 22697922 22697922) (.lf 24357260 25652863)) (.spT (.lf 22650405 22650405) (.lf 24309734 25617218)))) (.spT (.spC (.spT (.lf 12977347 13648818) (.lf 17961012 17961012)) (.spT (.spC (.lf 12926555 13598492) (.lf 12926555 13598492)) (.lf 17910994 17910994))) (.spC (.spT (.lf 22603511 22603511) (.lf 24274031 25574561)) (.spT (.lf 22557229 22557229) (.lf 24238560 25515442))))) (.spC (.spT (.spC (.spT (.spC (.lf 12871985 13525904) (.lf 12871985 13525904)) (.lf 17861587 17861587)) (.spT (.spC (.lf 12827838 13482163) (.lf 12821574 13469636)) (.lf 17812780 17812780))) (.spC (.spT (.lf 22511547 22511547) (.lf 24179544 25483138)) (.spT (.lf 22466457 22466457) (.lf 24144228 25436050)))) (.spT (.spC (.spT (.spC (.lf 12752705 13408358) (.lf 12752705 13408358)) (.lf 17764562 17764562)) (.spT (.spC (.lf 12715325 13363974) (.spT (.lf 11877599 11877599) (.lf 12721534 13363974))) (.lf 17716925 17716925))) (.spC (.spT (.lf 22421947 22421947) (.lf 24103199 25381834)) (.spT (.lf 22378007 22378007) (.lf 24067943 25346578))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B0d_sub_36_p0 c4_B0d_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B0d_sub_36_p2 c4_B0d_sub_36_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B0d_sub_36_p4 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_36_p5 c4_B0d_sub_36_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_36_p7 c4_B0d_sub_36_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_36_p9 c4_B0d_sub_36_p10))))

private theorem c4_B0d_sub_37_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11851761 11851761) (.lf 12688591 13330739)) (.spT (.lf 11826065 11826065) (.lf 12670022 13305981))) (.lf 17669858 17669858)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11800513 11800513) (.lf 12645243 13281622)) (.spT (.lf 11775101 11775101) (.lf 12620569 13256949))) (.lf 17623350 17623350)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22334628 22334628) (.lf 24025372 25299400)) (.spT (.lf 22291799 22291799) (.lf 23990161 25252453))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11749830 11749830) (.lf 12600761 13229152)) (.spT (.lf 11724697 11724697) (.lf 12576150 13204541))) (.lf 17577394 17577394)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11699702 11699702) (.lf 12551644 13180452)) (.spT (.lf 11674843 11674843) (.lf 12533249 13155926))) (.lf 17531979 17531979)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22249513 22249513) (.lf 23943328 25209392)) (.spT (.lf 22207758 22207758) (.lf 23908289 25174353))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11650120 11650120) (.lf 12510684 13134669)) (.spT (.lf 11625531 11625531) (.lf 12480259 13104244))) (.lf 17487097 17487097)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11601076 11601076) (.lf 12454329 13077542)) (.spT (.lf 11576752 11576752) (.lf 12436085 13053217))) (.lf 17442739 17442739)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22166528 22166528) (.lf 23876225 25129531)) (.spT (.lf 22125812 22125812) (.lf 23841267 25082921))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11552560 11552560) (.lf 12411825 13029915)) (.spT (.lf 11528497 11528497) (.lf 12387583 13005673))) (.lf 17398896 17398896)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11504564 11504564) (.lf 12364968 12981819)) (.spT (.lf 11480758 11480758) (.lf 12346882 12957704))) (.lf 17355560 17355560)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_37_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22085603 22085603) (.lf 23794708 25049103)) (.spT (.lf 22045891 22045891) (.lf 23759903 25014298))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_37 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11851761 11851761) (.lf 12688591 13330739)) (.spT (.lf 11826065 11826065) (.lf 12670022 13305981))) (.lf 17669858 17669858)) (.spT (.spC (.spT (.lf 11800513 11800513) (.lf 12645243 13281622)) (.spT (.lf 11775101 11775101) (.lf 12620569 13256949))) (.lf 17623350 17623350))) (.spC (.spT (.lf 22334628 22334628) (.lf 24025372 25299400)) (.spT (.lf 22291799 22291799) (.lf 23990161 25252453)))) (.spT (.spC (.spT (.spC (.spT (.lf 11749830 11749830) (.lf 12600761 13229152)) (.spT (.lf 11724697 11724697) (.lf 12576150 13204541))) (.lf 17577394 17577394)) (.spT (.spC (.spT (.lf 11699702 11699702) (.lf 12551644 13180452)) (.spT (.lf 11674843 11674843) (.lf 12533249 13155926))) (.lf 17531979 17531979))) (.spC (.spT (.lf 22249513 22249513) (.lf 23943328 25209392)) (.spT (.lf 22207758 22207758) (.lf 23908289 25174353))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11650120 11650120) (.lf 12510684 13134669)) (.spT (.lf 11625531 11625531) (.lf 12480259 13104244))) (.lf 17487097 17487097)) (.spT (.spC (.spT (.lf 11601076 11601076) (.lf 12454329 13077542)) (.spT (.lf 11576752 11576752) (.lf 12436085 13053217))) (.lf 17442739 17442739))) (.spC (.spT (.lf 22166528 22166528) (.lf 23876225 25129531)) (.spT (.lf 22125812 22125812) (.lf 23841267 25082921)))) (.spT (.spC (.spT (.spC (.spT (.lf 11552560 11552560) (.lf 12411825 13029915)) (.spT (.lf 11528497 11528497) (.lf 12387583 13005673))) (.lf 17398896 17398896)) (.spT (.spC (.spT (.lf 11504564 11504564) (.lf 12364968 12981819)) (.spT (.lf 11480758 11480758) (.lf 12346882 12957704))) (.lf 17355560 17355560))) (.spC (.spT (.lf 22085603 22085603) (.lf 23794708 25049103)) (.spT (.lf 22045891 22045891) (.lf 23759903 25014298)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩) (by decide +kernel) c4_B0d_sub_37_p0 c4_B0d_sub_37_p1) c4_B0d_sub_37_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩) (by decide +kernel) c4_B0d_sub_37_p3 c4_B0d_sub_37_p4) c4_B0d_sub_37_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩) (by decide +kernel) c4_B0d_sub_37_p6 c4_B0d_sub_37_p7) c4_B0d_sub_37_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩) (by decide +kernel) c4_B0d_sub_37_p9 c4_B0d_sub_37_p10) c4_B0d_sub_37_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16350619 16350619) (.lf 18084919 19081003)) (.spT (.lf 16303170 16303170) (.lf 18049632 19045716))) (.spT (.lf 16232680 16232680) (.lf 17979399 18957908))) (.lf 27474287 27474287)) (.spT (.spC (.spT (.lf 16139947 16139947) (.lf 17883121 18860381)) (.spT (.lf 16048616 16048616) (.lf 17795886 18773146))) (.lf 27309843 27309843))) (.spC (.spT (.spC (.spT (.lf 15958657 15958657) (.lf 17718038 18686398)) (.spT (.lf 15870039 15870039) (.lf 17631439 18599800))) (.lf 27150815 27150815)) (.spT (.spC (.spT (.lf 15782731 15782731) (.lf 17554656 18505118)) (.spT (.lf 15696704 15696704) (.lf 17469107 18428124))) (.lf 26996957 26996957)))) (.spC (.spC (.spT (.spC (.spT (.lf 15611932 15611932) (.lf 17384116 18334452)) (.spT (.lf 15528385 15528385) (.lf 17316143 18249485))) (.lf 26848040 26848040)) (.spT (.spC (.spT (.lf 15446038 15446038) (.lf 17240236 18170942)) (.spT (.lf 15364866 15364866) (.lf 17173022 18086925))) (.lf 26703849 26703849))) (.spC (.spT (.spC (.spT (.lf 15284842 15284842) (.lf 17088667 18010590)) (.spT (.lf 15205943 15205943) (.lf 17013936 17927554))) (.lf 25885420 27309972)) (.spT (.spC (.spT (.lf 15128145 15128145) (.lf 16939309 17846319)) (.spT (.lf 15051426 15051426) (.lf 16865050 17772060))) (.lf 25721668 27144630))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14975762 14975762) (.lf 16800140 17699237)) (.spT (.lf 14901133 14901133) (.lf 16734897 17617683))) (.lf 25632205 26959904)) (.spT (.spC (.spT (.lf 14827516 14827516) (.lf 16653343 17541424)) (.spT (.lf 14754892 14754892) (.lf 16588481 17476562))) (.spC (.lf 25482455 26798883) (.lf 25482455 26798883)))) (.spC (.spT (.spC (.spT (.lf 14683241 14683241) (.lf 16523806 17398815)) (.spT (.lf 14612543 14612543) (.lf 16459323 17334331))) (.spC (.lf 25333577 26781751) (.lf 25333577 26781751))) (.spT (.spC (.spT (.lf 14542780 14542780) (.lf 16379190 17255637)) (.spT (.lf 14473932 14473932) (.lf 16315084 17191531))) (.spC (.lf 25185572 26631836) (.lf 25185572 26631836))))) (.spC (.spC (.spT (.spC (.spT (.lf 14405982 14405982) (.lf 16267832 17119517)) (.spT (.lf 14338913 14338913) (.lf 16204099 17055784))) (.spC (.lf 25038840 26472956) (.lf 25038840 26472956))) (.spT (.spC (.spT (.lf 14272707 14272707) (.lf 16138223 16982620)) (.spT (.lf 14207348 14207348) (.lf 16075489 16919886))) (.spC (.lf 24972998 26395172) (.lf 24972998 26395172)))) (.spC (.spT (.spC (.spT (.lf 14142820 14142820) (.lf 16012602 16858461)) (.spT (.lf 14079107 14079107) (.lf 15950236 16780503))) (.spC (.lf 24906690 26247116) (.lf 24882367 26234954))) (.spT (.spC (.spT (.lf 14016193 14016193) (.lf 15895779 16722963)) (.spT (.lf 13954064 13954064) (.lf 18554812 18554812))) (.spC (.lf 24825033 26144373) (.spT (.lf 23155559 23155559) (.lf 24776546 26120130)))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13892706 13892706) (.lf 18497300 18497300)) (.spT (.lf 13832103 13832103) (.lf 18440534 18440534))) (.spC (.spT (.lf 23101894 23101894) (.lf 24734424 26074211)) (.spT (.lf 23048965 23048965) (.lf 24686115 26013824)))) (.spT (.spC (.spT (.lf 13772242 13772242) (.lf 18384499 18384499)) (.spT (.lf 13713110 13713110) (.lf 18329183 18329183))) (.spC (.spT (.lf 22996756 22996756) (.lf 24637923 25956720)) (.spT (.lf 22945255 22945255) (.lf 24589849 25920664))))) (.spC (.spT (.spC (.spT (.lf 13654693 13654693) (.lf 18274571 18274571)) (.spT (.lf 13596979 13596979) (.lf 18220652 18220652))) (.spC (.spT (.lf 22894449 22894449) (.lf 24524383 25859721)) (.spT (.lf 22844325 22844325) (.lf 24500387 25811728)))) (.spT (.spC (.spT (.lf 13539954 13539954) (.lf 18167412 18167412)) (.spT (.lf 13164920 13847819) (.lf 18114840 18114840))) (.spC (.spT (.lf 22794870 22794870) (.lf 24452744 25767762)) (.spT (.lf 22746073 22746073) (.lf 24404985 25708063)))))) (.spC (.spC (.spT (.spC (.spT (.lf 13066420 13738428) (.lf 18062924 18062924)) (.spT (.lf 13028139 13685514) (.lf 18011652 18011652))) (.spC (.spT (.lf 22697922 22697922) (.lf 24357260 25652863)) (.spT (.lf 22650405 22650405) (.lf 24309734 25617218)))) (.spT (.spC (.spT (.lf 12977347 13648818) (.lf 17961012 17961012)) (.spT (.spC (.lf 12926555 13598492) (.lf 12926555 13598492)) (.lf 17910994 17910994))) (.spC (.spT (.lf 22603511 22603511) (.lf 24274031 25574561)) (.spT (.lf 22557229 22557229) (.lf 24238560 25515442))))) (.spC (.spT (.spC (.spT (.spC (.lf 12871985 13525904) (.lf 12871985 13525904)) (.lf 17861587 17861587)) (.spT (.spC (.lf 12827838 13482163) (.lf 12821574 13469636)) (.lf 17812780 17812780))) (.spC (.spT (.lf 22511547 22511547) (.lf 24179544 25483138)) (.spT (.lf 22466457 22466457) (.lf 24144228 25436050)))) (.spT (.spC (.spT (.spC (.lf 12752705 13408358) (.lf 12752705 13408358)) (.lf 17764562 17764562)) (.spT (.spC (.lf 12715325 13363974) (.spT (.lf 11877599 11877599) (.lf 12721534 13363974))) (.lf 17716925 17716925))) (.spC (.spT (.lf 22421947 22421947) (.lf 24103199 25381834)) (.spT (.lf 22378007 22378007) (.lf 24067943 25346578))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11851761 11851761) (.lf 12688591 13330739)) (.spT (.lf 11826065 11826065) (.lf 12670022 13305981))) (.lf 17669858 17669858)) (.spT (.spC (.spT (.lf 11800513 11800513) (.lf 12645243 13281622)) (.spT (.lf 11775101 11775101) (.lf 12620569 13256949))) (.lf 17623350 17623350))) (.spC (.spT (.lf 22334628 22334628) (.lf 24025372 25299400)) (.spT (.lf 22291799 22291799) (.lf 23990161 25252453)))) (.spT (.spC (.spT (.spC (.spT (.lf 11749830 11749830) (.lf 12600761 13229152)) (.spT (.lf 11724697 11724697) (.lf 12576150 13204541))) (.lf 17577394 17577394)) (.spT (.spC (.spT (.lf 11699702 11699702) (.lf 12551644 13180452)) (.spT (.lf 11674843 11674843) (.lf 12533249 13155926))) (.lf 17531979 17531979))) (.spC (.spT (.lf 22249513 22249513) (.lf 23943328 25209392)) (.spT (.lf 22207758 22207758) (.lf 23908289 25174353))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11650120 11650120) (.lf 12510684 13134669)) (.spT (.lf 11625531 11625531) (.lf 12480259 13104244))) (.lf 17487097 17487097)) (.spT (.spC (.spT (.lf 11601076 11601076) (.lf 12454329 13077542)) (.spT (.lf 11576752 11576752) (.lf 12436085 13053217))) (.lf 17442739 17442739))) (.spC (.spT (.lf 22166528 22166528) (.lf 23876225 25129531)) (.spT (.lf 22125812 22125812) (.lf 23841267 25082921)))) (.spT (.spC (.spT (.spC (.spT (.lf 11552560 11552560) (.lf 12411825 13029915)) (.spT (.lf 11528497 11528497) (.lf 12387583 13005673))) (.lf 17398896 17398896)) (.spT (.spC (.spT (.lf 11504564 11504564) (.lf 12364968 12981819)) (.spT (.lf 11480758 11480758) (.lf 12346882 12957704))) (.lf 17355560 17355560))) (.spC (.spT (.lf 22085603 22085603) (.lf 23794708 25049103)) (.spT (.lf 22045891 22045891) (.lf 23759903 25014298)))))) = true) :=
  ⟨c4_B0d_sub_35, c4_B0d_sub_36, c4_B0d_sub_37⟩
