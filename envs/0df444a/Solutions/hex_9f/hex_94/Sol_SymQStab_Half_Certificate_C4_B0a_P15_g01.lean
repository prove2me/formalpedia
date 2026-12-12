-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P15_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:35.56074+00:00
-- url     : https://prove2.me/submissions/9b7723d5-3e6c-4beb-b77e-02c13be5afc8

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

private theorem c4_B0a_sub_232_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109827010 109827010) (.lf 120040577 120793847)) (.spT (.lf 109479813 109479813) (.lf 119690264 120385149))) (.lf 162858127 162858127)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109146239 109146239) (.lf 119381531 120094024)) (.spT (.lf 108826026 108826026) (.lf 119032463 119686777))) (.lf 161867161 161867161)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108518924 108518924) (.lf 118684062 119281798)) (.spT (.lf 108224696 108224696) (.lf 118394870 118992607))) (.lf 160954838 160954838)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107943115 107943115) (.lf 118106242 118667859)) (.spT (.lf 107673970 107673970) (.lf 117760903 118380076))) (.lf 160118334 160118334)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107417057 107417057) (.lf 117548740 118099667)) (.spT (.lf 107172185 107172185) (.lf 117262872 117756626))) (.lf 159355113 159355113)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106939174 106939174) (.lf 117074872 117501700)) (.spT (.lf 106717854 106717854) (.lf 116789602 117273484))) (.lf 158662900 158662900)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106508062 106508062) (.lf 116634298 117052069)) (.spT (.lf 106309649 106309649) (.lf 116407383 116768426))) (.lf 158039667 158039667)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106122472 106122472) (.lf 116164255 116572025)) (.spT (.lf 105946397 105946397) (.lf 115994259 116345363))) (.lf 157483614 157483614)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105781301 105781301) (.lf 115839234 116181833)) (.spT (.lf 105627068 105627068) (.lf 115726220 116012312))) (.lf 156993159 156993159)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105483589 105483589) (.lf 115556865 115843287)) (.spT (.lf 105350765 105350765) (.lf 115387840 115674262))) (.lf 156566923 156566923)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105228503 105228503) (.lf 115275293 115495717)) (.spT (.lf 105116721 105116721) (.lf 115162830 115383254))) (.lf 156203720 156203720)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105015341 105015341) (.lf 115050366 115260951)) (.spT (.lf 104924293 104924293) (.lf 114994216 115148652))) (.lf 155902548 155902548)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p12 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104843517 104843517) (.lf 114882355 115026900)) (.spT (.lf 104772956 104772956) (.lf 114826287 114970833))) (.lf 155662583 155662583)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p13 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104712564 104712564) (.lf 114770274 114904960)) (.spT (.lf 104662298 104662298) (.lf 114714261 114792934))) (.lf 155483175 155483175)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p14 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104622127 104622127) (.lf 114714234 114782992)) (.spT (.lf 104592022 104592022) (.lf 114658249 114727006))) (.lf 155363837 155363837)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_232_p15 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104571963 104571963) (.lf 114658249 114717096)) (.spT (.lf 104561937 104561937) (.lf 114658249 114661111))) (.lf 155304248 155304248)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_232 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 109827010 109827010) (.lf 120040577 120793847)) (.spT (.lf 109479813 109479813) (.lf 119690264 120385149))) (.lf 162858127 162858127)) (.spT (.spC (.spT (.lf 109146239 109146239) (.lf 119381531 120094024)) (.spT (.lf 108826026 108826026) (.lf 119032463 119686777))) (.lf 161867161 161867161))) (.spC (.spT (.spC (.spT (.lf 108518924 108518924) (.lf 118684062 119281798)) (.spT (.lf 108224696 108224696) (.lf 118394870 118992607))) (.lf 160954838 160954838)) (.spT (.spC (.spT (.lf 107943115 107943115) (.lf 118106242 118667859)) (.spT (.lf 107673970 107673970) (.lf 117760903 118380076))) (.lf 160118334 160118334)))) (.spC (.spC (.spT (.spC (.spT (.lf 107417057 107417057) (.lf 117548740 118099667)) (.spT (.lf 107172185 107172185) (.lf 117262872 117756626))) (.lf 159355113 159355113)) (.spT (.spC (.spT (.lf 106939174 106939174) (.lf 117074872 117501700)) (.spT (.lf 106717854 106717854) (.lf 116789602 117273484))) (.lf 158662900 158662900))) (.spC (.spT (.spC (.spT (.lf 106508062 106508062) (.lf 116634298 117052069)) (.spT (.lf 106309649 106309649) (.lf 116407383 116768426))) (.lf 158039667 158039667)) (.spT (.spC (.spT (.lf 106122472 106122472) (.lf 116164255 116572025)) (.spT (.lf 105946397 105946397) (.lf 115994259 116345363))) (.lf 157483614 157483614))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105781301 105781301) (.lf 115839234 116181833)) (.spT (.lf 105627068 105627068) (.lf 115726220 116012312))) (.lf 156993159 156993159)) (.spT (.spC (.spT (.lf 105483589 105483589) (.lf 115556865 115843287)) (.spT (.lf 105350765 105350765) (.lf 115387840 115674262))) (.lf 156566923 156566923))) (.spC (.spT (.spC (.spT (.lf 105228503 105228503) (.lf 115275293 115495717)) (.spT (.lf 105116721 105116721) (.lf 115162830 115383254))) (.lf 156203720 156203720)) (.spT (.spC (.spT (.lf 105015341 105015341) (.lf 115050366 115260951)) (.spT (.lf 104924293 104924293) (.lf 114994216 115148652))) (.lf 155902548 155902548)))) (.spC (.spC (.spT (.spC (.spT (.lf 104843517 104843517) (.lf 114882355 115026900)) (.spT (.lf 104772956 104772956) (.lf 114826287 114970833))) (.lf 155662583 155662583)) (.spT (.spC (.spT (.lf 104712564 104712564) (.lf 114770274 114904960)) (.spT (.lf 104662298 104662298) (.lf 114714261 114792934))) (.lf 155483175 155483175))) (.spC (.spT (.spC (.spT (.lf 104622127 104622127) (.lf 114714234 114782992)) (.spT (.lf 104592022 104592022) (.lf 114658249 114727006))) (.lf 155363837 155363837)) (.spT (.spC (.spT (.lf 104571963 104571963) (.lf 114658249 114717096)) (.spT (.lf 104561937 104561937) (.lf 114658249 114661111))) (.lf 155304248 155304248)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p0 c4_B0a_sub_232_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p2 c4_B0a_sub_232_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p4 c4_B0a_sub_232_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p6 c4_B0a_sub_232_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p8 c4_B0a_sub_232_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p10 c4_B0a_sub_232_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p12 c4_B0a_sub_232_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0a_sub_232_p14 c4_B0a_sub_232_p15))))

private theorem c4_B0a_sub_233_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205423275 205423275) (.lf 247988423 247988423)) (.spT (.lf 204173307 204173307) (.lf 246479453 246479453))) (.spC (.lf 308264514 312226451) (.spT (.lf 288785599 288785599) (.lf 307662435 311022293)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203022536 203022536) (.lf 245090234 245090234)) (.spT (.lf 201967401 201967401) (.lf 243816468 243816468))) (.spC (.lf 305271655 308190136) (.spT (.lf 285665535 285665535) (.lf 304377304 307593902)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201004702 201004702) (.lf 242654291 242654291)) (.spT (.lf 200131570 200131570) (.lf 241600239 241600239))) (.spC (.lf 302310055 304970199) (.spT (.lf 283068909 283068909) (.lf 302014831 304379750)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199345446 199345446) (.lf 240651225 240651225)) (.spT (.lf 198644062 198644062) (.lf 239804509 239804509))) (.spC (.lf 300758705 302399518) (.spT (.lf 280964957 280964957) (.lf 299877576 301812099)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198025420 198025420) (.lf 239057681 239057681)) (.spT (.lf 197487781 197487781) (.lf 238408639 238408639))) (.spC (.lf 299028729 300295994) (.spT (.lf 279329497 279329497) (.lf 298444689 300003974)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197029650 197029650) (.lf 237855580 237855580)) (.spT (.lf 196649762 196649762) (.lf 237396977 237396977))) (.spC (.lf 297862925 298752729) (.spT (.lf 278144191 278144191) (.lf 297572044 298461847)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196347080 196347080) (.lf 216174496 216688431)) (.spT (.lf 196120781 196120781) (.lf 216069045 216372078))) (.spC (.lf 297137845 297651780) (.lf 296847672 297506694))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_233_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195970252 195970252) (.lf 215963594 216101906)) (.spT (.lf 195895089 195895089) (.lf 215963594 215996506))) (.spC (.lf 296992829 297131141) (.lf 296702797 296841109))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_233 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 205423275 205423275) (.lf 247988423 247988423)) (.spT (.lf 204173307 204173307) (.lf 246479453 246479453))) (.spC (.lf 308264514 312226451) (.spT (.lf 288785599 288785599) (.lf 307662435 311022293)))) (.spT (.spC (.spT (.lf 203022536 203022536) (.lf 245090234 245090234)) (.spT (.lf 201967401 201967401) (.lf 243816468 243816468))) (.spC (.lf 305271655 308190136) (.spT (.lf 285665535 285665535) (.lf 304377304 307593902))))) (.spC (.spT (.spC (.spT (.lf 201004702 201004702) (.lf 242654291 242654291)) (.spT (.lf 200131570 200131570) (.lf 241600239 241600239))) (.spC (.lf 302310055 304970199) (.spT (.lf 283068909 283068909) (.lf 302014831 304379750)))) (.spT (.spC (.spT (.lf 199345446 199345446) (.lf 240651225 240651225)) (.spT (.lf 198644062 198644062) (.lf 239804509 239804509))) (.spC (.lf 300758705 302399518) (.spT (.lf 280964957 280964957) (.lf 299877576 301812099)))))) (.spC (.spC (.spT (.spC (.spT (.lf 198025420 198025420) (.lf 239057681 239057681)) (.spT (.lf 197487781 197487781) (.lf 238408639 238408639))) (.spC (.lf 299028729 300295994) (.spT (.lf 279329497 279329497) (.lf 298444689 300003974)))) (.spT (.spC (.spT (.lf 197029650 197029650) (.lf 237855580 237855580)) (.spT (.lf 196649762 196649762) (.lf 237396977 237396977))) (.spC (.lf 297862925 298752729) (.spT (.lf 278144191 278144191) (.lf 297572044 298461847))))) (.spC (.spT (.spC (.spT (.lf 196347080 196347080) (.lf 216174496 216688431)) (.spT (.lf 196120781 196120781) (.lf 216069045 216372078))) (.spC (.lf 297137845 297651780) (.lf 296847672 297506694))) (.spT (.spC (.spT (.lf 195970252 195970252) (.lf 215963594 216101906)) (.spT (.lf 195895089 195895089) (.lf 215963594 215996506))) (.spC (.lf 296992829 297131141) (.lf 296702797 296841109)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B0a_sub_233_p0 c4_B0a_sub_233_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B0a_sub_233_p2 c4_B0a_sub_233_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B0a_sub_233_p4 c4_B0a_sub_233_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B0a_sub_233_p6 c4_B0a_sub_233_p7)))

private theorem c4_B0a_sub_234_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 392285190 397888502) (.lf 473447643 482432724)) (.spT (.lf 387631968 392825718) (.lf 469679340 476547526))) (.spC (.spT (.lf 556145656 568027985) (.lf 596952989 610001242)) (.spT (.lf 550735678 560313380) (.lf 591146053 603032919)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_234_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 384625516 388551162) (.lf 466036533 471623628)) (.spT (.lf 382006471 385110281) (.lf 462863132 467617079))) (.spC (.spT (.lf 546320775 554760140) (.lf 586407205 595991897)) (.spT (.lf 543125917 549285792) (.lf 582977923 590276427)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_234_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 379815707 382228492) (.lf 460208664 464262122)) (.spT (.lf 377886116 379889933) (.lf 458861712 461683465))) (.spC (.spT (.lf 540540573 545060976) (.lf 580202879 585856491)) (.spT (.lf 538393557 542349014) (.lf 578504725 582460181)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_234_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 377781283 379019072) (.lf 457743628 458981417)) (.spT (.lf 377596729 377814093) (.lf 457520011 457737375))) (.spC (.spT (.lf 537907902 539505451) (.lf 577377035 580102274)) (.spT (.lf 537344057 538095839) (.lf 577377035 578128817)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_234 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 392285190 397888502) (.lf 473447643 482432724)) (.spT (.lf 387631968 392825718) (.lf 469679340 476547526))) (.spC (.spT (.lf 556145656 568027985) (.lf 596952989 610001242)) (.spT (.lf 550735678 560313380) (.lf 591146053 603032919)))) (.spT (.spC (.spT (.lf 384625516 388551162) (.lf 466036533 471623628)) (.spT (.lf 382006471 385110281) (.lf 462863132 467617079))) (.spC (.spT (.lf 546320775 554760140) (.lf 586407205 595991897)) (.spT (.lf 543125917 549285792) (.lf 582977923 590276427))))) (.spC (.spT (.spC (.spT (.lf 379815707 382228492) (.lf 460208664 464262122)) (.spT (.lf 377886116 379889933) (.lf 458861712 461683465))) (.spC (.spT (.lf 540540573 545060976) (.lf 580202879 585856491)) (.spT (.lf 538393557 542349014) (.lf 578504725 582460181)))) (.spT (.spC (.spT (.lf 377781283 379019072) (.lf 457743628 458981417)) (.spT (.lf 377596729 377814093) (.lf 457520011 457737375))) (.spC (.spT (.lf 537907902 539505451) (.lf 577377035 580102274)) (.spT (.lf 537344057 538095839) (.lf 577377035 578128817)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B0a_sub_234_p0 c4_B0a_sub_234_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B0a_sub_234_p2 c4_B0a_sub_234_p3))

private theorem c4_B0a_sub_235_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 755906499 774958447) (.lf 913930056 941127549)) (.spT (.lf 745632042 758259291) (.lf 899900740 918955852))) (.spC (.spT (.lf 1068162669 1105883174) (.lf 1144140767 1188565221)) (.spT (.lf 1054694081 1080278984) (.lf 1129714162 1159712011)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_235_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 737743799 745807958) (.lf 893896914 905147871)) (.spT (.lf 736305702 738806941) (.lf 892154425 896245957))) (.spC (.spT (.lf 1047568013 1062704397) (.lf 1122081219 1139409167)) (.spT (.lf 1046545995 1050737383) (.lf 1120986505 1127367320)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_235 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 755906499 774958447) (.lf 913930056 941127549)) (.spT (.lf 745632042 758259291) (.lf 899900740 918955852))) (.spC (.spT (.lf 1068162669 1105883174) (.lf 1144140767 1188565221)) (.spT (.lf 1054694081 1080278984) (.lf 1129714162 1159712011)))) (.spT (.spC (.spT (.lf 737743799 745807958) (.lf 893896914 905147871)) (.spT (.lf 736305702 738806941) (.lf 892154425 896245957))) (.spC (.spT (.lf 1047568013 1062704397) (.lf 1122081219 1139409167)) (.spT (.lf 1046545995 1050737383) (.lf 1120986505 1127367320))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B0a_sub_235_p0 c4_B0a_sub_235_p1)

private theorem c4_B0a_sub_236_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1430792956 1488556772) (.lf 1422409403 1471789668)) (.spC (.lf 1707126359 1795593887) (.lf 1707126359 1795593887))) (.spT (.lf 1415408373 1433673888) (.lf 1696665676 1724053050))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_236_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1970751820 2083780570) (.lf 1970751820 2083780570)) (.spC (.spT (.lf 2224462231 2397516335) (.lf 2281085335 2464625199)) (.lf 2216073623 2359767599))) (.spT (.lf 1962829472 1998356298) (.spC (.lf 2213794155 2259522798) (.lf 2213794155 2259522798)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_236 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1430792956 1488556772) (.lf 1422409403 1471789668)) (.spC (.lf 1707126359 1795593887) (.lf 1707126359 1795593887))) (.spT (.lf 1415408373 1433673888) (.lf 1696665676 1724053050))) (.spC (.spT (.spC (.lf 1970751820 2083780570) (.lf 1970751820 2083780570)) (.spC (.spT (.lf 2224462231 2397516335) (.lf 2281085335 2464625199)) (.lf 2216073623 2359767599))) (.spT (.lf 1962829472 1998356298) (.spC (.lf 2213794155 2259522798) (.lf 2213794155 2259522798))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0a_sub_236_p0 c4_B0a_sub_236_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 109827010 109827010) (.lf 120040577 120793847)) (.spT (.lf 109479813 109479813) (.lf 119690264 120385149))) (.lf 162858127 162858127)) (.spT (.spC (.spT (.lf 109146239 109146239) (.lf 119381531 120094024)) (.spT (.lf 108826026 108826026) (.lf 119032463 119686777))) (.lf 161867161 161867161))) (.spC (.spT (.spC (.spT (.lf 108518924 108518924) (.lf 118684062 119281798)) (.spT (.lf 108224696 108224696) (.lf 118394870 118992607))) (.lf 160954838 160954838)) (.spT (.spC (.spT (.lf 107943115 107943115) (.lf 118106242 118667859)) (.spT (.lf 107673970 107673970) (.lf 117760903 118380076))) (.lf 160118334 160118334)))) (.spC (.spC (.spT (.spC (.spT (.lf 107417057 107417057) (.lf 117548740 118099667)) (.spT (.lf 107172185 107172185) (.lf 117262872 117756626))) (.lf 159355113 159355113)) (.spT (.spC (.spT (.lf 106939174 106939174) (.lf 117074872 117501700)) (.spT (.lf 106717854 106717854) (.lf 116789602 117273484))) (.lf 158662900 158662900))) (.spC (.spT (.spC (.spT (.lf 106508062 106508062) (.lf 116634298 117052069)) (.spT (.lf 106309649 106309649) (.lf 116407383 116768426))) (.lf 158039667 158039667)) (.spT (.spC (.spT (.lf 106122472 106122472) (.lf 116164255 116572025)) (.spT (.lf 105946397 105946397) (.lf 115994259 116345363))) (.lf 157483614 157483614))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105781301 105781301) (.lf 115839234 116181833)) (.spT (.lf 105627068 105627068) (.lf 115726220 116012312))) (.lf 156993159 156993159)) (.spT (.spC (.spT (.lf 105483589 105483589) (.lf 115556865 115843287)) (.spT (.lf 105350765 105350765) (.lf 115387840 115674262))) (.lf 156566923 156566923))) (.spC (.spT (.spC (.spT (.lf 105228503 105228503) (.lf 115275293 115495717)) (.spT (.lf 105116721 105116721) (.lf 115162830 115383254))) (.lf 156203720 156203720)) (.spT (.spC (.spT (.lf 105015341 105015341) (.lf 115050366 115260951)) (.spT (.lf 104924293 104924293) (.lf 114994216 115148652))) (.lf 155902548 155902548)))) (.spC (.spC (.spT (.spC (.spT (.lf 104843517 104843517) (.lf 114882355 115026900)) (.spT (.lf 104772956 104772956) (.lf 114826287 114970833))) (.lf 155662583 155662583)) (.spT (.spC (.spT (.lf 104712564 104712564) (.lf 114770274 114904960)) (.spT (.lf 104662298 104662298) (.lf 114714261 114792934))) (.lf 155483175 155483175))) (.spC (.spT (.spC (.spT (.lf 104622127 104622127) (.lf 114714234 114782992)) (.spT (.lf 104592022 104592022) (.lf 114658249 114727006))) (.lf 155363837 155363837)) (.spT (.spC (.spT (.lf 104571963 104571963) (.lf 114658249 114717096)) (.spT (.lf 104561937 104561937) (.lf 114658249 114661111))) (.lf 155304248 155304248)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 205423275 205423275) (.lf 247988423 247988423)) (.spT (.lf 204173307 204173307) (.lf 246479453 246479453))) (.spC (.lf 308264514 312226451) (.spT (.lf 288785599 288785599) (.lf 307662435 311022293)))) (.spT (.spC (.spT (.lf 203022536 203022536) (.lf 245090234 245090234)) (.spT (.lf 201967401 201967401) (.lf 243816468 243816468))) (.spC (.lf 305271655 308190136) (.spT (.lf 285665535 285665535) (.lf 304377304 307593902))))) (.spC (.spT (.spC (.spT (.lf 201004702 201004702) (.lf 242654291 242654291)) (.spT (.lf 200131570 200131570) (.lf 241600239 241600239))) (.spC (.lf 302310055 304970199) (.spT (.lf 283068909 283068909) (.lf 302014831 304379750)))) (.spT (.spC (.spT (.lf 199345446 199345446) (.lf 240651225 240651225)) (.spT (.lf 198644062 198644062) (.lf 239804509 239804509))) (.spC (.lf 300758705 302399518) (.spT (.lf 280964957 280964957) (.lf 299877576 301812099)))))) (.spC (.spC (.spT (.spC (.spT (.lf 198025420 198025420) (.lf 239057681 239057681)) (.spT (.lf 197487781 197487781) (.lf 238408639 238408639))) (.spC (.lf 299028729 300295994) (.spT (.lf 279329497 279329497) (.lf 298444689 300003974)))) (.spT (.spC (.spT (.lf 197029650 197029650) (.lf 237855580 237855580)) (.spT (.lf 196649762 196649762) (.lf 237396977 237396977))) (.spC (.lf 297862925 298752729) (.spT (.lf 278144191 278144191) (.lf 297572044 298461847))))) (.spC (.spT (.spC (.spT (.lf 196347080 196347080) (.lf 216174496 216688431)) (.spT (.lf 196120781 196120781) (.lf 216069045 216372078))) (.spC (.lf 297137845 297651780) (.lf 296847672 297506694))) (.spT (.spC (.spT (.lf 195970252 195970252) (.lf 215963594 216101906)) (.spT (.lf 195895089 195895089) (.lf 215963594 215996506))) (.spC (.lf 296992829 297131141) (.lf 296702797 296841109)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 392285190 397888502) (.lf 473447643 482432724)) (.spT (.lf 387631968 392825718) (.lf 469679340 476547526))) (.spC (.spT (.lf 556145656 568027985) (.lf 596952989 610001242)) (.spT (.lf 550735678 560313380) (.lf 591146053 603032919)))) (.spT (.spC (.spT (.lf 384625516 388551162) (.lf 466036533 471623628)) (.spT (.lf 382006471 385110281) (.lf 462863132 467617079))) (.spC (.spT (.lf 546320775 554760140) (.lf 586407205 595991897)) (.spT (.lf 543125917 549285792) (.lf 582977923 590276427))))) (.spC (.spT (.spC (.spT (.lf 379815707 382228492) (.lf 460208664 464262122)) (.spT (.lf 377886116 379889933) (.lf 458861712 461683465))) (.spC (.spT (.lf 540540573 545060976) (.lf 580202879 585856491)) (.spT (.lf 538393557 542349014) (.lf 578504725 582460181)))) (.spT (.spC (.spT (.lf 377781283 379019072) (.lf 457743628 458981417)) (.spT (.lf 377596729 377814093) (.lf 457520011 457737375))) (.spC (.spT (.lf 537907902 539505451) (.lf 577377035 580102274)) (.spT (.lf 537344057 538095839) (.lf 577377035 578128817)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 755906499 774958447) (.lf 913930056 941127549)) (.spT (.lf 745632042 758259291) (.lf 899900740 918955852))) (.spC (.spT (.lf 1068162669 1105883174) (.lf 1144140767 1188565221)) (.spT (.lf 1054694081 1080278984) (.lf 1129714162 1159712011)))) (.spT (.spC (.spT (.lf 737743799 745807958) (.lf 893896914 905147871)) (.spT (.lf 736305702 738806941) (.lf 892154425 896245957))) (.spC (.spT (.lf 1047568013 1062704397) (.lf 1122081219 1139409167)) (.spT (.lf 1046545995 1050737383) (.lf 1120986505 1127367320))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1430792956 1488556772) (.lf 1422409403 1471789668)) (.spC (.lf 1707126359 1795593887) (.lf 1707126359 1795593887))) (.spT (.lf 1415408373 1433673888) (.lf 1696665676 1724053050))) (.spC (.spT (.spC (.lf 1970751820 2083780570) (.lf 1970751820 2083780570)) (.spC (.spT (.lf 2224462231 2397516335) (.lf 2281085335 2464625199)) (.lf 2216073623 2359767599))) (.spT (.lf 1962829472 1998356298) (.spC (.lf 2213794155 2259522798) (.lf 2213794155 2259522798))))) = true) :=
  ⟨c4_B0a_sub_232, c4_B0a_sub_233, c4_B0a_sub_234, c4_B0a_sub_235, c4_B0a_sub_236⟩
