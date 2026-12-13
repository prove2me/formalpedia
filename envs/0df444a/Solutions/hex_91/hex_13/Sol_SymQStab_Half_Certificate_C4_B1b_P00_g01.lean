-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:43.699194+00:00
-- url     : https://prove2.me/submissions/5fa85489-9269-42a6-9de1-e7d50a637d72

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_4_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13561861 13561861) (.lf 14691222 16595966)) (.spT (.lf 13493073 13493073) (.lf 14634002 16524441))) (.lf 18564191 20991846)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13425176 13425176) (.lf 14569811 16450750)) (.spT (.lf 13358154 13358154) (.lf 14505846 16379678))) (.lf 18446697 20847237)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13291988 13291988) (.lf 14442314 16308840)) (.spT (.lf 13226664 13226664) (.lf 14371726 16238252))) (.lf 18321023 20703610)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13162164 13162164) (.lf 14322895 16165939)) (.spT (.lf 13098473 13098473) (.lf 14266782 16095798))) (.lf 18205123 20560964)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13035576 13035576) (.lf 14210758 16034131)) (.spT (.lf 12973458 12973458) (.lf 14148339 15964777))) (.lf 18090441 20437528)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12912104 12912104) (.lf 14091751 15900325)) (.spT (.lf 12851502 12851502) (.lf 14043750 15831752))) (.lf 17976000 20296677)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12791636 12791636) (.lf 13982153 15770566)) (.spT (.lf 12732494 12732494) (.lf 13934432 15709211))) (.lf 17870978 20182955)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12674061 12674061) (.lf 13872475 15651366)) (.spT (.lf 12616327 12616327) (.lf 13825152 15583761))) (.lf 17766571 20052446)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p8 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12559278 12559278) (.lf 13772278 15523998)) (.spT (.lf 12502901 12502901) (.lf 13718638 15470357))) (.lf 17665348 19934607)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p9 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12447186 12447186) (.lf 13665153 15402696)) (.spT (.lf 12392120 12392120) (.lf 13611826 15349368))) (.lf 17562142 19814201)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p10 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12337692 12337692) (.lf 13565410 15281112)) (.spT (.lf 12283892 12283892) (.lf 13512368 15228071))) (.lf 17468038 19703096)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p11 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12230708 12230708) (.lf 13470925 15173401)) (.spT (.lf 12178129 12178129) (.lf 13424994 15120909))) (.lf 17374535 19592593)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p12 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12126146 12126146) (.lf 13379119 15066005)) (.spT (.lf 12074748 12074748) (.lf 13326908 15013793))) (.lf 17281378 19482202)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p13 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12023925 12023925) (.lf 13281537 14954355)) (.spT (.lf 11973669 11973669) (.lf 13242589 14915406))) (.lf 17188875 19372879)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p14 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11923969 11923969) (.lf 13188497 14851302)) (.spT (.lf 11874816 11874816) (.lf 13143551 14793514))) (.lf 17088289 19272260)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_4_p15 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11826201 11826201) (.lf 13098705 14743023)) (.spT (.lf 11778115 11778115) (.lf 13053934 14691856))) (.lf 17021668 19172329)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13561861 13561861) (.lf 14691222 16595966)) (.spT (.lf 13493073 13493073) (.lf 14634002 16524441))) (.lf 18564191 20991846)) (.spT (.spC (.spT (.lf 13425176 13425176) (.lf 14569811 16450750)) (.spT (.lf 13358154 13358154) (.lf 14505846 16379678))) (.lf 18446697 20847237))) (.spC (.spT (.spC (.spT (.lf 13291988 13291988) (.lf 14442314 16308840)) (.spT (.lf 13226664 13226664) (.lf 14371726 16238252))) (.lf 18321023 20703610)) (.spT (.spC (.spT (.lf 13162164 13162164) (.lf 14322895 16165939)) (.spT (.lf 13098473 13098473) (.lf 14266782 16095798))) (.lf 18205123 20560964)))) (.spC (.spC (.spT (.spC (.spT (.lf 13035576 13035576) (.lf 14210758 16034131)) (.spT (.lf 12973458 12973458) (.lf 14148339 15964777))) (.lf 18090441 20437528)) (.spT (.spC (.spT (.lf 12912104 12912104) (.lf 14091751 15900325)) (.spT (.lf 12851502 12851502) (.lf 14043750 15831752))) (.lf 17976000 20296677))) (.spC (.spT (.spC (.spT (.lf 12791636 12791636) (.lf 13982153 15770566)) (.spT (.lf 12732494 12732494) (.lf 13934432 15709211))) (.lf 17870978 20182955)) (.spT (.spC (.spT (.lf 12674061 12674061) (.lf 13872475 15651366)) (.spT (.lf 12616327 12616327) (.lf 13825152 15583761))) (.lf 17766571 20052446))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12559278 12559278) (.lf 13772278 15523998)) (.spT (.lf 12502901 12502901) (.lf 13718638 15470357))) (.lf 17665348 19934607)) (.spT (.spC (.spT (.lf 12447186 12447186) (.lf 13665153 15402696)) (.spT (.lf 12392120 12392120) (.lf 13611826 15349368))) (.lf 17562142 19814201))) (.spC (.spT (.spC (.spT (.lf 12337692 12337692) (.lf 13565410 15281112)) (.spT (.lf 12283892 12283892) (.lf 13512368 15228071))) (.lf 17468038 19703096)) (.spT (.spC (.spT (.lf 12230708 12230708) (.lf 13470925 15173401)) (.spT (.lf 12178129 12178129) (.lf 13424994 15120909))) (.lf 17374535 19592593)))) (.spC (.spC (.spT (.spC (.spT (.lf 12126146 12126146) (.lf 13379119 15066005)) (.spT (.lf 12074748 12074748) (.lf 13326908 15013793))) (.lf 17281378 19482202)) (.spT (.spC (.spT (.lf 12023925 12023925) (.lf 13281537 14954355)) (.spT (.lf 11973669 11973669) (.lf 13242589 14915406))) (.lf 17188875 19372879))) (.spC (.spT (.spC (.spT (.lf 11923969 11923969) (.lf 13188497 14851302)) (.spT (.lf 11874816 11874816) (.lf 13143551 14793514))) (.lf 17088289 19272260)) (.spT (.spC (.spT (.lf 11826201 11826201) (.lf 13098705 14743023)) (.spT (.lf 11778115 11778115) (.lf 13053934 14691856))) (.lf 17021668 19172329)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p0 c4_B1b_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p2 c4_B1b_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p4 c4_B1b_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p6 c4_B1b_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p8 c4_B1b_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p10 c4_B1b_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p12 c4_B1b_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B1b_sub_4_p14 c4_B1b_sub_4_p15))))

private theorem c4_B1b_sub_5_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11730550 11730550) (.lf 13005676 14638449)) (.spT (.lf 11683498 11683498) (.lf 12967685 14594126))) (.lf 16937384 19079033)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11636950 11636950) (.lf 12929693 14545141)) (.spT (.lf 11590897 11590897) (.lf 12879334 14494782))) (.lf 16838432 18980081)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11545333 11545333) (.lf 12841564 14443055)) (.spT (.lf 11500249 11500249) (.lf 12791451 14392942))) (.lf 16756292 18881417)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11455638 11455638) (.lf 12757277 14349889)) (.spT (.lf 11411492 11411492) (.lf 12720029 14306434))) (.lf 16690965 18783427)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11367804 11367804) (.lf 12676664 14262409)) (.spT (.lf 11324567 11324567) (.lf 12639598 14212987))) (.lf 16609744 18702188)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11281774 11281774) (.lf 12596444 14162322)) (.spT (.lf 11239419 11239419) (.lf 12559559 14119288))) (.lf 21784705 21784705)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11197494 11197494) (.lf 12525719 14083470)) (.spT (.lf 11155993 11155993) (.lf 12483073 14034732))) (.lf 21706363 21706363)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11114910 11114910) (.lf 12440427 13988501)) (.spT (.lf 11074238 11074238) (.lf 12404051 13946063))) (.lf 21629738 21629738)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p8 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11033971 11033971) (.lf 12368816 13902974)) (.spT (.lf 10994103 10994103) (.lf 12332614 13854705))) (.lf 21554776 21554776)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p9 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10954628 10954628) (.lf 12300829 13821082)) (.spT (.lf 10915541 10915541) (.lf 12264862 13773125))) (.lf 21481429 21481429)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p10 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10876836 10876836) (.lf 12233123 13739585)) (.spT (.lf 10838507 10838507) (.lf 12191432 13697895))) (.lf 21409648 21409648)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p11 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10800548 10800548) (.lf 12155768 13654365)) (.spT (.lf 10762955 10762955) (.lf 12126105 13618769))) (.lf 21339387 21339387)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p12 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10725722 10725722) (.lf 12090552 13578011)) (.spT (.lf 10688844 10688844) (.lf 12055131 13542590))) (.lf 21270602 21270602)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p13 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10652316 10652316) (.lf 12023946 13499571)) (.spT (.lf 10616133 10616133) (.lf 11988754 13458513))) (.lf 21203250 21203250)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p14 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10580289 10580289) (.lf 11957614 13421626)) (.spT (.lf 10544781 10544781) (.lf 11922650 13386662))) (.lf 21137290 21137290)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_5_p15 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10509604 10509604) (.lf 11893593 13347719)) (.spT (.lf 10474753 10474753) (.lf 11858748 13312874))) (.lf 21072682 21072682)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11730550 11730550) (.lf 13005676 14638449)) (.spT (.lf 11683498 11683498) (.lf 12967685 14594126))) (.lf 16937384 19079033)) (.spT (.spC (.spT (.lf 11636950 11636950) (.lf 12929693 14545141)) (.spT (.lf 11590897 11590897) (.lf 12879334 14494782))) (.lf 16838432 18980081))) (.spC (.spT (.spC (.spT (.lf 11545333 11545333) (.lf 12841564 14443055)) (.spT (.lf 11500249 11500249) (.lf 12791451 14392942))) (.lf 16756292 18881417)) (.spT (.spC (.spT (.lf 11455638 11455638) (.lf 12757277 14349889)) (.spT (.lf 11411492 11411492) (.lf 12720029 14306434))) (.lf 16690965 18783427)))) (.spC (.spC (.spT (.spC (.spT (.lf 11367804 11367804) (.lf 12676664 14262409)) (.spT (.lf 11324567 11324567) (.lf 12639598 14212987))) (.lf 16609744 18702188)) (.spT (.spC (.spT (.lf 11281774 11281774) (.lf 12596444 14162322)) (.spT (.lf 11239419 11239419) (.lf 12559559 14119288))) (.lf 21784705 21784705))) (.spC (.spT (.spC (.spT (.lf 11197494 11197494) (.lf 12525719 14083470)) (.spT (.lf 11155993 11155993) (.lf 12483073 14034732))) (.lf 21706363 21706363)) (.spT (.spC (.spT (.lf 11114910 11114910) (.lf 12440427 13988501)) (.spT (.lf 11074238 11074238) (.lf 12404051 13946063))) (.lf 21629738 21629738))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11033971 11033971) (.lf 12368816 13902974)) (.spT (.lf 10994103 10994103) (.lf 12332614 13854705))) (.lf 21554776 21554776)) (.spT (.spC (.spT (.lf 10954628 10954628) (.lf 12300829 13821082)) (.spT (.lf 10915541 10915541) (.lf 12264862 13773125))) (.lf 21481429 21481429))) (.spC (.spT (.spC (.spT (.lf 10876836 10876836) (.lf 12233123 13739585)) (.spT (.lf 10838507 10838507) (.lf 12191432 13697895))) (.lf 21409648 21409648)) (.spT (.spC (.spT (.lf 10800548 10800548) (.lf 12155768 13654365)) (.spT (.lf 10762955 10762955) (.lf 12126105 13618769))) (.lf 21339387 21339387)))) (.spC (.spC (.spT (.spC (.spT (.lf 10725722 10725722) (.lf 12090552 13578011)) (.spT (.lf 10688844 10688844) (.lf 12055131 13542590))) (.lf 21270602 21270602)) (.spT (.spC (.spT (.lf 10652316 10652316) (.lf 12023946 13499571)) (.spT (.lf 10616133 10616133) (.lf 11988754 13458513))) (.lf 21203250 21203250))) (.spC (.spT (.spC (.spT (.lf 10580289 10580289) (.lf 11957614 13421626)) (.spT (.lf 10544781 10544781) (.lf 11922650 13386662))) (.lf 21137290 21137290)) (.spT (.spC (.spT (.lf 10509604 10509604) (.lf 11893593 13347719)) (.spT (.lf 10474753 10474753) (.lf 11858748 13312874))) (.lf 21072682 21072682)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p0 c4_B1b_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p2 c4_B1b_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p4 c4_B1b_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p6 c4_B1b_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p8 c4_B1b_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p10 c4_B1b_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p12 c4_B1b_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B1b_sub_5_p14 c4_B1b_sub_5_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13561861 13561861) (.lf 14691222 16595966)) (.spT (.lf 13493073 13493073) (.lf 14634002 16524441))) (.lf 18564191 20991846)) (.spT (.spC (.spT (.lf 13425176 13425176) (.lf 14569811 16450750)) (.spT (.lf 13358154 13358154) (.lf 14505846 16379678))) (.lf 18446697 20847237))) (.spC (.spT (.spC (.spT (.lf 13291988 13291988) (.lf 14442314 16308840)) (.spT (.lf 13226664 13226664) (.lf 14371726 16238252))) (.lf 18321023 20703610)) (.spT (.spC (.spT (.lf 13162164 13162164) (.lf 14322895 16165939)) (.spT (.lf 13098473 13098473) (.lf 14266782 16095798))) (.lf 18205123 20560964)))) (.spC (.spC (.spT (.spC (.spT (.lf 13035576 13035576) (.lf 14210758 16034131)) (.spT (.lf 12973458 12973458) (.lf 14148339 15964777))) (.lf 18090441 20437528)) (.spT (.spC (.spT (.lf 12912104 12912104) (.lf 14091751 15900325)) (.spT (.lf 12851502 12851502) (.lf 14043750 15831752))) (.lf 17976000 20296677))) (.spC (.spT (.spC (.spT (.lf 12791636 12791636) (.lf 13982153 15770566)) (.spT (.lf 12732494 12732494) (.lf 13934432 15709211))) (.lf 17870978 20182955)) (.spT (.spC (.spT (.lf 12674061 12674061) (.lf 13872475 15651366)) (.spT (.lf 12616327 12616327) (.lf 13825152 15583761))) (.lf 17766571 20052446))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12559278 12559278) (.lf 13772278 15523998)) (.spT (.lf 12502901 12502901) (.lf 13718638 15470357))) (.lf 17665348 19934607)) (.spT (.spC (.spT (.lf 12447186 12447186) (.lf 13665153 15402696)) (.spT (.lf 12392120 12392120) (.lf 13611826 15349368))) (.lf 17562142 19814201))) (.spC (.spT (.spC (.spT (.lf 12337692 12337692) (.lf 13565410 15281112)) (.spT (.lf 12283892 12283892) (.lf 13512368 15228071))) (.lf 17468038 19703096)) (.spT (.spC (.spT (.lf 12230708 12230708) (.lf 13470925 15173401)) (.spT (.lf 12178129 12178129) (.lf 13424994 15120909))) (.lf 17374535 19592593)))) (.spC (.spC (.spT (.spC (.spT (.lf 12126146 12126146) (.lf 13379119 15066005)) (.spT (.lf 12074748 12074748) (.lf 13326908 15013793))) (.lf 17281378 19482202)) (.spT (.spC (.spT (.lf 12023925 12023925) (.lf 13281537 14954355)) (.spT (.lf 11973669 11973669) (.lf 13242589 14915406))) (.lf 17188875 19372879))) (.spC (.spT (.spC (.spT (.lf 11923969 11923969) (.lf 13188497 14851302)) (.spT (.lf 11874816 11874816) (.lf 13143551 14793514))) (.lf 17088289 19272260)) (.spT (.spC (.spT (.lf 11826201 11826201) (.lf 13098705 14743023)) (.spT (.lf 11778115 11778115) (.lf 13053934 14691856))) (.lf 17021668 19172329)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11730550 11730550) (.lf 13005676 14638449)) (.spT (.lf 11683498 11683498) (.lf 12967685 14594126))) (.lf 16937384 19079033)) (.spT (.spC (.spT (.lf 11636950 11636950) (.lf 12929693 14545141)) (.spT (.lf 11590897 11590897) (.lf 12879334 14494782))) (.lf 16838432 18980081))) (.spC (.spT (.spC (.spT (.lf 11545333 11545333) (.lf 12841564 14443055)) (.spT (.lf 11500249 11500249) (.lf 12791451 14392942))) (.lf 16756292 18881417)) (.spT (.spC (.spT (.lf 11455638 11455638) (.lf 12757277 14349889)) (.spT (.lf 11411492 11411492) (.lf 12720029 14306434))) (.lf 16690965 18783427)))) (.spC (.spC (.spT (.spC (.spT (.lf 11367804 11367804) (.lf 12676664 14262409)) (.spT (.lf 11324567 11324567) (.lf 12639598 14212987))) (.lf 16609744 18702188)) (.spT (.spC (.spT (.lf 11281774 11281774) (.lf 12596444 14162322)) (.spT (.lf 11239419 11239419) (.lf 12559559 14119288))) (.lf 21784705 21784705))) (.spC (.spT (.spC (.spT (.lf 11197494 11197494) (.lf 12525719 14083470)) (.spT (.lf 11155993 11155993) (.lf 12483073 14034732))) (.lf 21706363 21706363)) (.spT (.spC (.spT (.lf 11114910 11114910) (.lf 12440427 13988501)) (.spT (.lf 11074238 11074238) (.lf 12404051 13946063))) (.lf 21629738 21629738))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11033971 11033971) (.lf 12368816 13902974)) (.spT (.lf 10994103 10994103) (.lf 12332614 13854705))) (.lf 21554776 21554776)) (.spT (.spC (.spT (.lf 10954628 10954628) (.lf 12300829 13821082)) (.spT (.lf 10915541 10915541) (.lf 12264862 13773125))) (.lf 21481429 21481429))) (.spC (.spT (.spC (.spT (.lf 10876836 10876836) (.lf 12233123 13739585)) (.spT (.lf 10838507 10838507) (.lf 12191432 13697895))) (.lf 21409648 21409648)) (.spT (.spC (.spT (.lf 10800548 10800548) (.lf 12155768 13654365)) (.spT (.lf 10762955 10762955) (.lf 12126105 13618769))) (.lf 21339387 21339387)))) (.spC (.spC (.spT (.spC (.spT (.lf 10725722 10725722) (.lf 12090552 13578011)) (.spT (.lf 10688844 10688844) (.lf 12055131 13542590))) (.lf 21270602 21270602)) (.spT (.spC (.spT (.lf 10652316 10652316) (.lf 12023946 13499571)) (.spT (.lf 10616133 10616133) (.lf 11988754 13458513))) (.lf 21203250 21203250))) (.spC (.spT (.spC (.spT (.lf 10580289 10580289) (.lf 11957614 13421626)) (.spT (.lf 10544781 10544781) (.lf 11922650 13386662))) (.lf 21137290 21137290)) (.spT (.spC (.spT (.lf 10509604 10509604) (.lf 11893593 13347719)) (.spT (.lf 10474753 10474753) (.lf 11858748 13312874))) (.lf 21072682 21072682)))))) = true) :=
  ⟨c4_B1b_sub_4, c4_B1b_sub_5⟩
