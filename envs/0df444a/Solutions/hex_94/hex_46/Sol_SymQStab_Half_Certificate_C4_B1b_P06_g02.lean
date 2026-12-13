-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:45:19.774047+00:00
-- url     : https://prove2.me/submissions/86efacaa-a7dc-45c5-a2bd-e0ab434fba63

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

private theorem c4_B1b_sub_113_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105495228 105495228) (.lf 110103496 120160067)) (.spT (.lf 105306992 105306992) (.lf 109996078 119945231))) (.lf 156069371 156069371)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105131892 105131892) (.lf 109835055 119687830)) (.spT (.lf 104969377 104969377) (.lf 109727847 119473413))) (.lf 155689115 155689115)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104818931 104818931) (.lf 109620952 119288117)) (.spT (.lf 104680067 104680067) (.lf 109513900 119074014))) (.lf 155376318 155376318)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104552324 104552324) (.lf 109460453 118942008)) (.spT (.lf 104435269 104435269) (.lf 109407005 118781666))) (.lf 155125657 155125657)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104328494 104328494) (.lf 109300423 118639082)) (.spT (.lf 104231610 104231610) (.lf 109300423 118478817))) (.lf 154932399 154932399)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104144252 104144252) (.lf 109193684 118345136)) (.spT (.lf 104066073 104066073) (.lf 109193684 118238345))) (.lf 154792321 154792321)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103996745 103996745) (.lf 109140263 118103576)) (.spT (.lf 103935957 103935957) (.lf 109140263 118050180))) (.lf 154701642 154701642)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103883413 103883413) (.lf 109140263 117968954)) (.spT (.lf 103838835 103838835) (.lf 109140263 117862163))) (.lf 154656975 154656975)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103801956 103801956) (.lf 109085542 117833976)) (.spT (.lf 103772524 103772524) (.lf 109085542 117727134))) (.lf 154655271 154655271)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103750299 103750299) (.lf 109138806 117654057)) (.spT (.lf 103735052 103735052) (.lf 109138806 117654057))) (.lf 154693782 154693782)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103726567 103726567) (.lf 109191836 117624104)) (.spT (.lf 103724636 103724636) (.lf 109245335 117570605))) (.lf 154770028 154770028)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103729064 103729064) (.lf 109352072 117549876)) (.spT (.lf 103739662 103739662) (.lf 109352072 117549876))) (.lf 154881761 154881761)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p12 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103756251 103756251) (.lf 109405023 117518393)) (.spT (.lf 103778661 103778661) (.lf 109458653 117518393))) (.lf 155026945 155026945)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p13 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103806729 103806729) (.lf 109565363 117550233)) (.spT (.lf 103840299 103840299) (.lf 109565363 117550233))) (.lf 155203731 155203731)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p14 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103879224 103879224) (.lf 109726068 117582155)) (.spT (.lf 103923362 103923362) (.lf 109726068 117582155))) (.lf 155410433 155410433)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_113_p15 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103972577 103972577) (.lf 109832802 117666903)) (.spT (.lf 104026740 104026740) (.lf 109940587 117666903))) (.lf 155645517 155645517)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_113 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105495228 105495228) (.lf 110103496 120160067)) (.spT (.lf 105306992 105306992) (.lf 109996078 119945231))) (.lf 156069371 156069371)) (.spT (.spC (.spT (.lf 105131892 105131892) (.lf 109835055 119687830)) (.spT (.lf 104969377 104969377) (.lf 109727847 119473413))) (.lf 155689115 155689115))) (.spC (.spT (.spC (.spT (.lf 104818931 104818931) (.lf 109620952 119288117)) (.spT (.lf 104680067 104680067) (.lf 109513900 119074014))) (.lf 155376318 155376318)) (.spT (.spC (.spT (.lf 104552324 104552324) (.lf 109460453 118942008)) (.spT (.lf 104435269 104435269) (.lf 109407005 118781666))) (.lf 155125657 155125657)))) (.spC (.spC (.spT (.spC (.spT (.lf 104328494 104328494) (.lf 109300423 118639082)) (.spT (.lf 104231610 104231610) (.lf 109300423 118478817))) (.lf 154932399 154932399)) (.spT (.spC (.spT (.lf 104144252 104144252) (.lf 109193684 118345136)) (.spT (.lf 104066073 104066073) (.lf 109193684 118238345))) (.lf 154792321 154792321))) (.spC (.spT (.spC (.spT (.lf 103996745 103996745) (.lf 109140263 118103576)) (.spT (.lf 103935957 103935957) (.lf 109140263 118050180))) (.lf 154701642 154701642)) (.spT (.spC (.spT (.lf 103883413 103883413) (.lf 109140263 117968954)) (.spT (.lf 103838835 103838835) (.lf 109140263 117862163))) (.lf 154656975 154656975))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103801956 103801956) (.lf 109085542 117833976)) (.spT (.lf 103772524 103772524) (.lf 109085542 117727134))) (.lf 154655271 154655271)) (.spT (.spC (.spT (.lf 103750299 103750299) (.lf 109138806 117654057)) (.spT (.lf 103735052 103735052) (.lf 109138806 117654057))) (.lf 154693782 154693782))) (.spC (.spT (.spC (.spT (.lf 103726567 103726567) (.lf 109191836 117624104)) (.spT (.lf 103724636 103724636) (.lf 109245335 117570605))) (.lf 154770028 154770028)) (.spT (.spC (.spT (.lf 103729064 103729064) (.lf 109352072 117549876)) (.spT (.lf 103739662 103739662) (.lf 109352072 117549876))) (.lf 154881761 154881761)))) (.spC (.spC (.spT (.spC (.spT (.lf 103756251 103756251) (.lf 109405023 117518393)) (.spT (.lf 103778661 103778661) (.lf 109458653 117518393))) (.lf 155026945 155026945)) (.spT (.spC (.spT (.lf 103806729 103806729) (.lf 109565363 117550233)) (.spT (.lf 103840299 103840299) (.lf 109565363 117550233))) (.lf 155203731 155203731))) (.spC (.spT (.spC (.spT (.lf 103879224 103879224) (.lf 109726068 117582155)) (.spT (.lf 103923362 103923362) (.lf 109726068 117582155))) (.lf 155410433 155410433)) (.spT (.spC (.spT (.lf 103972577 103972577) (.lf 109832802 117666903)) (.spT (.lf 104026740 104026740) (.lf 109940587 117666903))) (.lf 155645517 155645517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p0 c4_B1b_sub_113_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p2 c4_B1b_sub_113_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p4 c4_B1b_sub_113_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p6 c4_B1b_sub_113_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p8 c4_B1b_sub_113_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p10 c4_B1b_sub_113_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p12 c4_B1b_sub_113_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B1b_sub_113_p14 c4_B1b_sub_113_p15))))

private theorem c4_B1b_sub_114_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196605322 196605322) (.lf 205170704 226375030)) (.spT (.lf 196201132 196201132) (.lf 204870747 225875102))) (.lf 280611784 312792321)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195878908 195878908) (.lf 204970537 225514102)) (.spT (.lf 195632194 195632194) (.lf 204570985 224914773))) (.lf 297003880 297003880)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195455248 195455248) (.lf 204870405 224705403)) (.spT (.lf 195342948 195342948) (.lf 204670727 224306046))) (.lf 296729707 296729707)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195290714 195290714) (.lf 204870796 224067213)) (.spT (.lf 195294438 195294438) (.lf 205070865 224067213))) (.lf 296815987 296815987)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195350427 195350427) (.lf 205164949 223890635)) (.spT (.lf 195455354 195455354) (.lf 205465778 223890635))) (.lf 297215239 297215239)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195606214 195606214) (.lf 205766606 223863548)) (.spT (.lf 195800287 195800287) (.lf 206169083 223964167))) (.lf 297889054 297889054)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196035111 196035111) (.lf 206570585 224154973)) (.spT (.lf 196308447 196308447) (.lf 206974635 224255985))) (.lf 298806096 298806096)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_114_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196618259 196618259) (.lf 207480687 224545253)) (.spT (.lf 196962693 196962693) (.lf 207886715 224748267))) (.lf 299940606 299940606)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_114 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 196605322 196605322) (.lf 205170704 226375030)) (.spT (.lf 196201132 196201132) (.lf 204870747 225875102))) (.lf 280611784 312792321)) (.spT (.spC (.spT (.lf 195878908 195878908) (.lf 204970537 225514102)) (.spT (.lf 195632194 195632194) (.lf 204570985 224914773))) (.lf 297003880 297003880))) (.spC (.spT (.spC (.spT (.lf 195455248 195455248) (.lf 204870405 224705403)) (.spT (.lf 195342948 195342948) (.lf 204670727 224306046))) (.lf 296729707 296729707)) (.spT (.spC (.spT (.lf 195290714 195290714) (.lf 204870796 224067213)) (.spT (.lf 195294438 195294438) (.lf 205070865 224067213))) (.lf 296815987 296815987)))) (.spC (.spC (.spT (.spC (.spT (.lf 195350427 195350427) (.lf 205164949 223890635)) (.spT (.lf 195455354 195455354) (.lf 205465778 223890635))) (.lf 297215239 297215239)) (.spT (.spC (.spT (.lf 195606214 195606214) (.lf 205766606 223863548)) (.spT (.lf 195800287 195800287) (.lf 206169083 223964167))) (.lf 297889054 297889054))) (.spC (.spT (.spC (.spT (.lf 196035111 196035111) (.lf 206570585 224154973)) (.spT (.lf 196308447 196308447) (.lf 206974635 224255985))) (.lf 298806096 298806096)) (.spT (.spC (.spT (.lf 196618259 196618259) (.lf 207480687 224545253)) (.spT (.lf 196962693 196962693) (.lf 207886715 224748267))) (.lf 299940606 299940606))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B1b_sub_114_p0 c4_B1b_sub_114_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B1b_sub_114_p2 c4_B1b_sub_114_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B1b_sub_114_p4 c4_B1b_sub_114_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B1b_sub_114_p6 c4_B1b_sub_114_p7)))

private theorem c4_B1b_sub_115_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 354278533 398485725) (.lf 390928036 442007010)) (.spT (.lf 354105630 396599068) (.lf 390737247 440099113))) (.spC (.lf 536075203 616917144) (.lf 536075203 616917144))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_115_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 354558234 395664384) (.lf 391236672 439220029)) (.spT (.lf 355214806 395346181) (.lf 392383993 438646368))) (.lf 536999757 612911921)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_115_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 356373823 395476239) (.lf 393664288 438533270)) (.spT (.lf 357769999 395693121) (.lf 395206557 438918838))) (.lf 541050986 612038588)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_115_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 359515218 396303674) (.lf 397134394 439740248)) (.spT (.lf 361244056 397022943) (.lf 399475068 440715529))) (.lf 547428797 613975992)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_115 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 354278533 398485725) (.lf 390928036 442007010)) (.spT (.lf 354105630 396599068) (.lf 390737247 440099113))) (.spC (.lf 536075203 616917144) (.lf 536075203 616917144))) (.spT (.spC (.spT (.lf 354558234 395664384) (.lf 391236672 439220029)) (.spT (.lf 355214806 395346181) (.lf 392383993 438646368))) (.lf 536999757 612911921))) (.spC (.spT (.spC (.spT (.lf 356373823 395476239) (.lf 393664288 438533270)) (.spT (.lf 357769999 395693121) (.lf 395206557 438918838))) (.lf 541050986 612038588)) (.spT (.spC (.spT (.lf 359515218 396303674) (.lf 397134394 439740248)) (.spT (.lf 361244056 397022943) (.lf 399475068 440715529))) (.lf 547428797 613975992)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B1b_sub_115_p0 c4_B1b_sub_115_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B1b_sub_115_p2 c4_B1b_sub_115_p3))

private theorem c4_B1b_sub_116_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 675438204 791806195) (.lf 745311121 882058714)) (.spT (.lf 679545776 788535536) (.lf 748231048 876218862))) (.spC (.lf 1012743380 1235928184) (.lf 1012743380 1235928184))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_116_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 684710903 787329091) (.lf 755543065 875869294)) (.spT (.lf 692109547 790090536) (.lf 763707086 878095845))) (.spC (.lf 1029672227 1227582310) (.lf 1029672227 1227582310))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_116 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 675438204 791806195) (.lf 745311121 882058714)) (.spT (.lf 679545776 788535536) (.lf 748231048 876218862))) (.spC (.lf 1012743380 1235928184) (.lf 1012743380 1235928184))) (.spT (.spC (.spT (.lf 684710903 787329091) (.lf 755543065 875869294)) (.spT (.lf 692109547 790090536) (.lf 763707086 878095845))) (.spC (.lf 1029672227 1227582310) (.lf 1029672227 1227582310)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B1b_sub_116_p0 c4_B1b_sub_116_p1)

theorem c4_B1b_sub_117 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1269773791 1594718685) (.lf 1508534675 1947433627)) (.spT (.lf 1288446935 1583951038) (.lf 1525212825 1936346781))) (.spC (.spT (.lf 1739983144 2313960651) (.lf 1848280850 2494456827)) (.spT (.lf 1750390701 2284476090) (.lf 1855486623 2458427961)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105495228 105495228) (.lf 110103496 120160067)) (.spT (.lf 105306992 105306992) (.lf 109996078 119945231))) (.lf 156069371 156069371)) (.spT (.spC (.spT (.lf 105131892 105131892) (.lf 109835055 119687830)) (.spT (.lf 104969377 104969377) (.lf 109727847 119473413))) (.lf 155689115 155689115))) (.spC (.spT (.spC (.spT (.lf 104818931 104818931) (.lf 109620952 119288117)) (.spT (.lf 104680067 104680067) (.lf 109513900 119074014))) (.lf 155376318 155376318)) (.spT (.spC (.spT (.lf 104552324 104552324) (.lf 109460453 118942008)) (.spT (.lf 104435269 104435269) (.lf 109407005 118781666))) (.lf 155125657 155125657)))) (.spC (.spC (.spT (.spC (.spT (.lf 104328494 104328494) (.lf 109300423 118639082)) (.spT (.lf 104231610 104231610) (.lf 109300423 118478817))) (.lf 154932399 154932399)) (.spT (.spC (.spT (.lf 104144252 104144252) (.lf 109193684 118345136)) (.spT (.lf 104066073 104066073) (.lf 109193684 118238345))) (.lf 154792321 154792321))) (.spC (.spT (.spC (.spT (.lf 103996745 103996745) (.lf 109140263 118103576)) (.spT (.lf 103935957 103935957) (.lf 109140263 118050180))) (.lf 154701642 154701642)) (.spT (.spC (.spT (.lf 103883413 103883413) (.lf 109140263 117968954)) (.spT (.lf 103838835 103838835) (.lf 109140263 117862163))) (.lf 154656975 154656975))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103801956 103801956) (.lf 109085542 117833976)) (.spT (.lf 103772524 103772524) (.lf 109085542 117727134))) (.lf 154655271 154655271)) (.spT (.spC (.spT (.lf 103750299 103750299) (.lf 109138806 117654057)) (.spT (.lf 103735052 103735052) (.lf 109138806 117654057))) (.lf 154693782 154693782))) (.spC (.spT (.spC (.spT (.lf 103726567 103726567) (.lf 109191836 117624104)) (.spT (.lf 103724636 103724636) (.lf 109245335 117570605))) (.lf 154770028 154770028)) (.spT (.spC (.spT (.lf 103729064 103729064) (.lf 109352072 117549876)) (.spT (.lf 103739662 103739662) (.lf 109352072 117549876))) (.lf 154881761 154881761)))) (.spC (.spC (.spT (.spC (.spT (.lf 103756251 103756251) (.lf 109405023 117518393)) (.spT (.lf 103778661 103778661) (.lf 109458653 117518393))) (.lf 155026945 155026945)) (.spT (.spC (.spT (.lf 103806729 103806729) (.lf 109565363 117550233)) (.spT (.lf 103840299 103840299) (.lf 109565363 117550233))) (.lf 155203731 155203731))) (.spC (.spT (.spC (.spT (.lf 103879224 103879224) (.lf 109726068 117582155)) (.spT (.lf 103923362 103923362) (.lf 109726068 117582155))) (.lf 155410433 155410433)) (.spT (.spC (.spT (.lf 103972577 103972577) (.lf 109832802 117666903)) (.spT (.lf 104026740 104026740) (.lf 109940587 117666903))) (.lf 155645517 155645517)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 196605322 196605322) (.lf 205170704 226375030)) (.spT (.lf 196201132 196201132) (.lf 204870747 225875102))) (.lf 280611784 312792321)) (.spT (.spC (.spT (.lf 195878908 195878908) (.lf 204970537 225514102)) (.spT (.lf 195632194 195632194) (.lf 204570985 224914773))) (.lf 297003880 297003880))) (.spC (.spT (.spC (.spT (.lf 195455248 195455248) (.lf 204870405 224705403)) (.spT (.lf 195342948 195342948) (.lf 204670727 224306046))) (.lf 296729707 296729707)) (.spT (.spC (.spT (.lf 195290714 195290714) (.lf 204870796 224067213)) (.spT (.lf 195294438 195294438) (.lf 205070865 224067213))) (.lf 296815987 296815987)))) (.spC (.spC (.spT (.spC (.spT (.lf 195350427 195350427) (.lf 205164949 223890635)) (.spT (.lf 195455354 195455354) (.lf 205465778 223890635))) (.lf 297215239 297215239)) (.spT (.spC (.spT (.lf 195606214 195606214) (.lf 205766606 223863548)) (.spT (.lf 195800287 195800287) (.lf 206169083 223964167))) (.lf 297889054 297889054))) (.spC (.spT (.spC (.spT (.lf 196035111 196035111) (.lf 206570585 224154973)) (.spT (.lf 196308447 196308447) (.lf 206974635 224255985))) (.lf 298806096 298806096)) (.spT (.spC (.spT (.lf 196618259 196618259) (.lf 207480687 224545253)) (.spT (.lf 196962693 196962693) (.lf 207886715 224748267))) (.lf 299940606 299940606))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 354278533 398485725) (.lf 390928036 442007010)) (.spT (.lf 354105630 396599068) (.lf 390737247 440099113))) (.spC (.lf 536075203 616917144) (.lf 536075203 616917144))) (.spT (.spC (.spT (.lf 354558234 395664384) (.lf 391236672 439220029)) (.spT (.lf 355214806 395346181) (.lf 392383993 438646368))) (.lf 536999757 612911921))) (.spC (.spT (.spC (.spT (.lf 356373823 395476239) (.lf 393664288 438533270)) (.spT (.lf 357769999 395693121) (.lf 395206557 438918838))) (.lf 541050986 612038588)) (.spT (.spC (.spT (.lf 359515218 396303674) (.lf 397134394 439740248)) (.spT (.lf 361244056 397022943) (.lf 399475068 440715529))) (.lf 547428797 613975992)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 675438204 791806195) (.lf 745311121 882058714)) (.spT (.lf 679545776 788535536) (.lf 748231048 876218862))) (.spC (.lf 1012743380 1235928184) (.lf 1012743380 1235928184))) (.spT (.spC (.spT (.lf 684710903 787329091) (.lf 755543065 875869294)) (.spT (.lf 692109547 790090536) (.lf 763707086 878095845))) (.spC (.lf 1029672227 1227582310) (.lf 1029672227 1227582310)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1269773791 1594718685) (.lf 1508534675 1947433627)) (.spT (.lf 1288446935 1583951038) (.lf 1525212825 1936346781))) (.spC (.spT (.lf 1739983144 2313960651) (.lf 1848280850 2494456827)) (.spT (.lf 1750390701 2284476090) (.lf 1855486623 2458427961)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B1b_sub_113, c4_B1b_sub_114, c4_B1b_sub_115, c4_B1b_sub_116, c4_B1b_sub_117, c4_B1b_bot_s1_2⟩
