-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:25:32.058399+00:00
-- url     : https://prove2.me/submissions/6247de26-42db-4508-8f05-711570f0ee73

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

private theorem c4_B0d_sub_5_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11558168 11558168) (.lf 13211127 14046745)) (.spT (.lf 11511807 11511807) (.lf 13172461 13995189))) (.lf 21877849 21877849)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11465943 11465943) (.lf 13126087 13950493)) (.spT (.lf 11420567 11420567) (.lf 13074963 13899369))) (.lf 21791354 21791354)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11375672 11375672) (.lf 13035333 13856914)) (.spT (.lf 11331251 11331251) (.lf 12990887 13812468))) (.lf 21706841 21706841)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11287295 11287295) (.lf 12952914 13767500)) (.spT (.lf 11243798 11243798) (.lf 12915003 13716952))) (.lf 21624247 21624247)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11200752 11200752) (.lf 12869117 13678848)) (.spT (.lf 11158151 11158151) (.lf 12831488 13634947))) (.lf 21543511 21543511)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11115987 11115987) (.lf 12787679 13590507)) (.spT (.lf 11074254 11074254) (.lf 12743993 13540579))) (.lf 21464576 21464576)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11032945 11032945) (.lf 12703316 13501306)) (.spT (.lf 10992054 10992054) (.lf 12672423 13464234))) (.lf 21387385 21387385)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10951574 10951574) (.lf 12629221 13424325)) (.spT (.lf 10911500 10911500) (.lf 12592293 13381243))) (.lf 21311885 21311885)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p8 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10871825 10871825) (.lf 12555959 13337928)) (.spT (.lf 10832543 10832543) (.lf 12525319 13301161))) (.lf 21238026 21238026)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p9 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10793648 10793648) (.lf 12485034 13260129)) (.spT (.lf 10755136 10755136) (.lf 12448617 13223712))) (.lf 21165756 21165756)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p10 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10716999 10716999) (.lf 12409555 13176251)) (.spT (.lf 10679233 10679233) (.lf 12373092 13139788))) (.lf 21095030 21095030)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p11 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10641833 10641833) (.lf 12339648 13102972)) (.spT (.lf 10604792 10604792) (.lf 12303532 13066856))) (.lf 21025802 21025802)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p12 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10568106 10568106) (.lf 12266004 13030539)) (.spT (.lf 10531770 10531770) (.lf 12230138 12994674))) (.lf 20958027 20958027)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p13 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10495778 10495778) (.lf 12200320 12956058)) (.spT (.lf 10460127 10460127) (.lf 12170549 12920332))) (.lf 20891665 20891665)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p14 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10424810 10424810) (.lf 12133021 12883792)) (.spT (.lf 10389824 10389824) (.lf 12103443 12842382))) (.lf 20826674 20826674)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_5_p15 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10355164 10355164) (.lf 12068041 12810006)) (.spT (.lf 10320825 10320825) (.lf 12032685 12780543))) (.lf 20763016 20763016)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11558168 11558168) (.lf 13211127 14046745)) (.spT (.lf 11511807 11511807) (.lf 13172461 13995189))) (.lf 21877849 21877849)) (.spT (.spC (.spT (.lf 11465943 11465943) (.lf 13126087 13950493)) (.spT (.lf 11420567 11420567) (.lf 13074963 13899369))) (.lf 21791354 21791354))) (.spC (.spT (.spC (.spT (.lf 11375672 11375672) (.lf 13035333 13856914)) (.spT (.lf 11331251 11331251) (.lf 12990887 13812468))) (.lf 21706841 21706841)) (.spT (.spC (.spT (.lf 11287295 11287295) (.lf 12952914 13767500)) (.spT (.lf 11243798 11243798) (.lf 12915003 13716952))) (.lf 21624247 21624247)))) (.spC (.spC (.spT (.spC (.spT (.lf 11200752 11200752) (.lf 12869117 13678848)) (.spT (.lf 11158151 11158151) (.lf 12831488 13634947))) (.lf 21543511 21543511)) (.spT (.spC (.spT (.lf 11115987 11115987) (.lf 12787679 13590507)) (.spT (.lf 11074254 11074254) (.lf 12743993 13540579))) (.lf 21464576 21464576))) (.spC (.spT (.spC (.spT (.lf 11032945 11032945) (.lf 12703316 13501306)) (.spT (.lf 10992054 10992054) (.lf 12672423 13464234))) (.lf 21387385 21387385)) (.spT (.spC (.spT (.lf 10951574 10951574) (.lf 12629221 13424325)) (.spT (.lf 10911500 10911500) (.lf 12592293 13381243))) (.lf 21311885 21311885))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10871825 10871825) (.lf 12555959 13337928)) (.spT (.lf 10832543 10832543) (.lf 12525319 13301161))) (.lf 21238026 21238026)) (.spT (.spC (.spT (.lf 10793648 10793648) (.lf 12485034 13260129)) (.spT (.lf 10755136 10755136) (.lf 12448617 13223712))) (.lf 21165756 21165756))) (.spC (.spT (.spC (.spT (.lf 10716999 10716999) (.lf 12409555 13176251)) (.spT (.lf 10679233 10679233) (.lf 12373092 13139788))) (.lf 21095030 21095030)) (.spT (.spC (.spT (.lf 10641833 10641833) (.lf 12339648 13102972)) (.spT (.lf 10604792 10604792) (.lf 12303532 13066856))) (.lf 21025802 21025802)))) (.spC (.spC (.spT (.spC (.spT (.lf 10568106 10568106) (.lf 12266004 13030539)) (.spT (.lf 10531770 10531770) (.lf 12230138 12994674))) (.lf 20958027 20958027)) (.spT (.spC (.spT (.lf 10495778 10495778) (.lf 12200320 12956058)) (.spT (.lf 10460127 10460127) (.lf 12170549 12920332))) (.lf 20891665 20891665))) (.spC (.spT (.spC (.spT (.lf 10424810 10424810) (.lf 12133021 12883792)) (.spT (.lf 10389824 10389824) (.lf 12103443 12842382))) (.lf 20826674 20826674)) (.spT (.spC (.spT (.lf 10355164 10355164) (.lf 12068041 12810006)) (.spT (.lf 10320825 10320825) (.lf 12032685 12780543))) (.lf 20763016 20763016)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p0 c4_B0d_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p2 c4_B0d_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p4 c4_B0d_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p6 c4_B0d_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p8 c4_B0d_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p10 c4_B0d_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p12 c4_B0d_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B0d_sub_5_p14 c4_B0d_sub_5_p15))))

private theorem c4_B0d_sub_6_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10286803 10286803) (.lf 12005869 12743326)) (.spT (.lf 10253093 10253093) (.lf 11970833 12708290))) (.lf 20700652 20700652)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10219691 10219691) (.lf 11935796 12674275)) (.spT (.lf 10186593 10186593) (.lf 11906713 12639375))) (.lf 20639548 20639548)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10153795 10153795) (.lf 11877706 12603600)) (.spT (.lf 10121293 10121293) (.lf 11842942 12574630))) (.lf 20579668 20579668)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10089083 10089083) (.lf 11809657 12534539)) (.spT (.lf 10057160 10057160) (.lf 11786681 12505819))) (.lf 20520979 20520979)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10025521 10025521) (.lf 11752158 12478138)) (.spT (.lf 9994163 9994163) (.lf 11729272 12443808))) (.lf 20463448 20463448)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9963081 9963081) (.lf 11694942 12408403)) (.spT (.lf 9932272 9932272) (.lf 11666432 12374190))) (.lf 20407045 20407045)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9901733 9901733) (.lf 11638010 12350382)) (.spT (.lf 9871459 9871459) (.lf 11615280 12316287))) (.lf 20351739 20351739)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_6_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9841448 9841448) (.lf 11586983 12284492)) (.spT (.lf 9811696 9811696) (.lf 11553004 12256176))) (.lf 20297501 20297501)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10286803 10286803) (.lf 12005869 12743326)) (.spT (.lf 10253093 10253093) (.lf 11970833 12708290))) (.lf 20700652 20700652)) (.spT (.spC (.spT (.lf 10219691 10219691) (.lf 11935796 12674275)) (.spT (.lf 10186593 10186593) (.lf 11906713 12639375))) (.lf 20639548 20639548))) (.spC (.spT (.spC (.spT (.lf 10153795 10153795) (.lf 11877706 12603600)) (.spT (.lf 10121293 10121293) (.lf 11842942 12574630))) (.lf 20579668 20579668)) (.spT (.spC (.spT (.lf 10089083 10089083) (.lf 11809657 12534539)) (.spT (.lf 10057160 10057160) (.lf 11786681 12505819))) (.lf 20520979 20520979)))) (.spC (.spC (.spT (.spC (.spT (.lf 10025521 10025521) (.lf 11752158 12478138)) (.spT (.lf 9994163 9994163) (.lf 11729272 12443808))) (.lf 20463448 20463448)) (.spT (.spC (.spT (.lf 9963081 9963081) (.lf 11694942 12408403)) (.spT (.lf 9932272 9932272) (.lf 11666432 12374190))) (.lf 20407045 20407045))) (.spC (.spT (.spC (.spT (.lf 9901733 9901733) (.lf 11638010 12350382)) (.spT (.lf 9871459 9871459) (.lf 11615280 12316287))) (.lf 20351739 20351739)) (.spT (.spC (.spT (.lf 9841448 9841448) (.lf 11586983 12284492)) (.spT (.lf 9811696 9811696) (.lf 11553004 12256176))) (.lf 20297501 20297501))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B0d_sub_6_p0 c4_B0d_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B0d_sub_6_p2 c4_B0d_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B0d_sub_6_p4 c4_B0d_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B0d_sub_6_p6 c4_B0d_sub_6_p7)))

private theorem c4_B0d_sub_7_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9782199 9782199) (.lf 11524962 12227225)) (.spT (.lf 9752955 9752955) (.lf 11491098 12193361))) (.lf 20244303 20244303)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9723959 9723959) (.lf 11469957 12166353)) (.spT (.lf 9695210 9695210) (.lf 11447576 12143973))) (.lf 20192118 20192118)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9367710 9924515) (.lf 11419685 12110314)) (.spT (.lf 9349414 9900904) (.lf 11397381 12082434))) (.lf 20140921 20140921)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9320134 9880809) (.lf 11361687 12055507)) (.spT (.lf 9301948 9851799) (.lf 11339518 12022253))) (.lf 20090686 20090686)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 9279326 9828289) (.lf 9270264 9823758)) (.lf 11311940 11993465)) (.spT (.spC (.spT (.lf 8484447 8484447) (.lf 9256660 9811474)) (.spT (.lf 8470689 8470689) (.lf 9247620 9793394))) (.lf 11284309 11971361))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20041388 20041388) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8456987 8456987) (.lf 9232157 9783010)) (.spT (.lf 8443341 8443341) (.lf 9218627 9769479))) (.lf 11259937 11938232)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8429750 8429750) (.lf 9205132 9755239)) (.spT (.lf 8416215 8416215) (.lf 9191628 9741735))) (.lf 11237956 11910755)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p8 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19993003 19993003) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p9 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8402734 8402734) (.lf 9183666 9729498)) (.spT (.lf 8389308 8389308) (.lf 9165782 9711614))) (.lf 11216033 11889281)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p10 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8375936 8375936) (.lf 9147845 9698956)) (.spT (.lf 8362617 8362617) (.lf 9138929 9681124))) (.lf 11183174 11856422)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p11 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19945510 19945510) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p12 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8349352 8349352) (.lf 9130017 9674697)) (.spT (.lf 8336140 8336140) (.lf 9116669 9656899))) (.lf 11161380 11827958)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p13 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8322981 8322981) (.lf 9103269 9648187)) (.spT (.lf 8309874 8309874) (.lf 9089947 9630425))) (.lf 11139537 11806115)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_7_p14 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19898887 19898887) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9782199 9782199) (.lf 11524962 12227225)) (.spT (.lf 9752955 9752955) (.lf 11491098 12193361))) (.lf 20244303 20244303)) (.spT (.spC (.spT (.lf 9723959 9723959) (.lf 11469957 12166353)) (.spT (.lf 9695210 9695210) (.lf 11447576 12143973))) (.lf 20192118 20192118))) (.spC (.spT (.spC (.spT (.lf 9367710 9924515) (.lf 11419685 12110314)) (.spT (.lf 9349414 9900904) (.lf 11397381 12082434))) (.lf 20140921 20140921)) (.spT (.spC (.spT (.lf 9320134 9880809) (.lf 11361687 12055507)) (.spT (.lf 9301948 9851799) (.lf 11339518 12022253))) (.lf 20090686 20090686)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9279326 9828289) (.lf 9270264 9823758)) (.lf 11311940 11993465)) (.spT (.spC (.spT (.lf 8484447 8484447) (.lf 9256660 9811474)) (.spT (.lf 8470689 8470689) (.lf 9247620 9793394))) (.lf 11284309 11971361))) (.lf 20041388 20041388)) (.spT (.spC (.spT (.spC (.spT (.lf 8456987 8456987) (.lf 9232157 9783010)) (.spT (.lf 8443341 8443341) (.lf 9218627 9769479))) (.lf 11259937 11938232)) (.spT (.spC (.spT (.lf 8429750 8429750) (.lf 9205132 9755239)) (.spT (.lf 8416215 8416215) (.lf 9191628 9741735))) (.lf 11237956 11910755))) (.lf 19993003 19993003))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8402734 8402734) (.lf 9183666 9729498)) (.spT (.lf 8389308 8389308) (.lf 9165782 9711614))) (.lf 11216033 11889281)) (.spT (.spC (.spT (.lf 8375936 8375936) (.lf 9147845 9698956)) (.spT (.lf 8362617 8362617) (.lf 9138929 9681124))) (.lf 11183174 11856422))) (.lf 19945510 19945510)) (.spT (.spC (.spT (.spC (.spT (.lf 8349352 8349352) (.lf 9130017 9674697)) (.spT (.lf 8336140 8336140) (.lf 9116669 9656899))) (.lf 11161380 11827958)) (.spT (.spC (.spT (.lf 8322981 8322981) (.lf 9103269 9648187)) (.spT (.lf 8309874 8309874) (.lf 9089947 9630425))) (.lf 11139537 11806115))) (.lf 19898887 19898887))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B0d_sub_7_p0 c4_B0d_sub_7_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B0d_sub_7_p2 c4_B0d_sub_7_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0d_sub_7_p4 c4_B0d_sub_7_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩) (by decide +kernel) c4_B0d_sub_7_p6 c4_B0d_sub_7_p7) c4_B0d_sub_7_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩) (by decide +kernel) c4_B0d_sub_7_p9 c4_B0d_sub_7_p10) c4_B0d_sub_7_p11) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩) (by decide +kernel) c4_B0d_sub_7_p12 c4_B0d_sub_7_p13) c4_B0d_sub_7_p14))))

private theorem c4_B0d_sub_8_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 33272647 35754506) (.lf 33272647 35754506)) (.lf 37195623 39968072)) (.lf 37068923 39841372)) (.lf 36817242 39589691)) (.spC (.lf 36175081 38804828) (.lf 36175081 38804828))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_8_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35547682 38141890) (.lf 35547682 38141890)) (.spC (.lf 34996555 37521872) (.spC (.lf 34876938 37368079) (.lf 34876938 37368079)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_8_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34629548 37106037) (.lf 34629548 37106037)) (.spC (.lf 34393744 36853389) (.lf 34393744 36853389))) (.spC (.spC (.lf 34175845 36602001) (.lf 34175845 36602001)) (.spC (.lf 33992909 36385804) (.lf 33992909 36385804)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_8_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33762797 36155719) (.lf 33762797 36155719)) (.spC (.lf 33598261 35958276) (.spT (.lf 30596467 30596467) (.lf 33565450 35892655)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_8_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30502992 30502992) (.lf 33467335 35794443)) (.spT (.lf 30411906 30411906) (.lf 33385708 35712816))) (.spC (.spT (.lf 30323128 30323128) (.lf 33304239 35631252)) (.spT (.lf 30236580 30236580) (.lf 33239255 35533776)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_8 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33272647 35754506) (.lf 33272647 35754506)) (.lf 37195623 39968072)) (.lf 37068923 39841372)) (.lf 36817242 39589691)) (.spC (.lf 36175081 38804828) (.lf 36175081 38804828))) (.spC (.spC (.lf 35547682 38141890) (.lf 35547682 38141890)) (.spC (.lf 34996555 37521872) (.spC (.lf 34876938 37368079) (.lf 34876938 37368079))))) (.spC (.spC (.spC (.spC (.lf 34629548 37106037) (.lf 34629548 37106037)) (.spC (.lf 34393744 36853389) (.lf 34393744 36853389))) (.spC (.spC (.lf 34175845 36602001) (.lf 34175845 36602001)) (.spC (.lf 33992909 36385804) (.lf 33992909 36385804)))) (.spC (.spC (.spC (.lf 33762797 36155719) (.lf 33762797 36155719)) (.spC (.lf 33598261 35958276) (.spT (.lf 30596467 30596467) (.lf 33565450 35892655)))) (.spC (.spC (.spT (.lf 30502992 30502992) (.lf 33467335 35794443)) (.spT (.lf 30411906 30411906) (.lf 33385708 35712816))) (.spC (.spT (.lf 30323128 30323128) (.lf 33304239 35631252)) (.spT (.lf 30236580 30236580) (.lf 33239255 35533776))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0d_sub_8_p0 c4_B0d_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B0d_sub_8_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B0d_sub_8_p3 c4_B0d_sub_8_p4)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11558168 11558168) (.lf 13211127 14046745)) (.spT (.lf 11511807 11511807) (.lf 13172461 13995189))) (.lf 21877849 21877849)) (.spT (.spC (.spT (.lf 11465943 11465943) (.lf 13126087 13950493)) (.spT (.lf 11420567 11420567) (.lf 13074963 13899369))) (.lf 21791354 21791354))) (.spC (.spT (.spC (.spT (.lf 11375672 11375672) (.lf 13035333 13856914)) (.spT (.lf 11331251 11331251) (.lf 12990887 13812468))) (.lf 21706841 21706841)) (.spT (.spC (.spT (.lf 11287295 11287295) (.lf 12952914 13767500)) (.spT (.lf 11243798 11243798) (.lf 12915003 13716952))) (.lf 21624247 21624247)))) (.spC (.spC (.spT (.spC (.spT (.lf 11200752 11200752) (.lf 12869117 13678848)) (.spT (.lf 11158151 11158151) (.lf 12831488 13634947))) (.lf 21543511 21543511)) (.spT (.spC (.spT (.lf 11115987 11115987) (.lf 12787679 13590507)) (.spT (.lf 11074254 11074254) (.lf 12743993 13540579))) (.lf 21464576 21464576))) (.spC (.spT (.spC (.spT (.lf 11032945 11032945) (.lf 12703316 13501306)) (.spT (.lf 10992054 10992054) (.lf 12672423 13464234))) (.lf 21387385 21387385)) (.spT (.spC (.spT (.lf 10951574 10951574) (.lf 12629221 13424325)) (.spT (.lf 10911500 10911500) (.lf 12592293 13381243))) (.lf 21311885 21311885))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10871825 10871825) (.lf 12555959 13337928)) (.spT (.lf 10832543 10832543) (.lf 12525319 13301161))) (.lf 21238026 21238026)) (.spT (.spC (.spT (.lf 10793648 10793648) (.lf 12485034 13260129)) (.spT (.lf 10755136 10755136) (.lf 12448617 13223712))) (.lf 21165756 21165756))) (.spC (.spT (.spC (.spT (.lf 10716999 10716999) (.lf 12409555 13176251)) (.spT (.lf 10679233 10679233) (.lf 12373092 13139788))) (.lf 21095030 21095030)) (.spT (.spC (.spT (.lf 10641833 10641833) (.lf 12339648 13102972)) (.spT (.lf 10604792 10604792) (.lf 12303532 13066856))) (.lf 21025802 21025802)))) (.spC (.spC (.spT (.spC (.spT (.lf 10568106 10568106) (.lf 12266004 13030539)) (.spT (.lf 10531770 10531770) (.lf 12230138 12994674))) (.lf 20958027 20958027)) (.spT (.spC (.spT (.lf 10495778 10495778) (.lf 12200320 12956058)) (.spT (.lf 10460127 10460127) (.lf 12170549 12920332))) (.lf 20891665 20891665))) (.spC (.spT (.spC (.spT (.lf 10424810 10424810) (.lf 12133021 12883792)) (.spT (.lf 10389824 10389824) (.lf 12103443 12842382))) (.lf 20826674 20826674)) (.spT (.spC (.spT (.lf 10355164 10355164) (.lf 12068041 12810006)) (.spT (.lf 10320825 10320825) (.lf 12032685 12780543))) (.lf 20763016 20763016)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10286803 10286803) (.lf 12005869 12743326)) (.spT (.lf 10253093 10253093) (.lf 11970833 12708290))) (.lf 20700652 20700652)) (.spT (.spC (.spT (.lf 10219691 10219691) (.lf 11935796 12674275)) (.spT (.lf 10186593 10186593) (.lf 11906713 12639375))) (.lf 20639548 20639548))) (.spC (.spT (.spC (.spT (.lf 10153795 10153795) (.lf 11877706 12603600)) (.spT (.lf 10121293 10121293) (.lf 11842942 12574630))) (.lf 20579668 20579668)) (.spT (.spC (.spT (.lf 10089083 10089083) (.lf 11809657 12534539)) (.spT (.lf 10057160 10057160) (.lf 11786681 12505819))) (.lf 20520979 20520979)))) (.spC (.spC (.spT (.spC (.spT (.lf 10025521 10025521) (.lf 11752158 12478138)) (.spT (.lf 9994163 9994163) (.lf 11729272 12443808))) (.lf 20463448 20463448)) (.spT (.spC (.spT (.lf 9963081 9963081) (.lf 11694942 12408403)) (.spT (.lf 9932272 9932272) (.lf 11666432 12374190))) (.lf 20407045 20407045))) (.spC (.spT (.spC (.spT (.lf 9901733 9901733) (.lf 11638010 12350382)) (.spT (.lf 9871459 9871459) (.lf 11615280 12316287))) (.lf 20351739 20351739)) (.spT (.spC (.spT (.lf 9841448 9841448) (.lf 11586983 12284492)) (.spT (.lf 9811696 9811696) (.lf 11553004 12256176))) (.lf 20297501 20297501))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9782199 9782199) (.lf 11524962 12227225)) (.spT (.lf 9752955 9752955) (.lf 11491098 12193361))) (.lf 20244303 20244303)) (.spT (.spC (.spT (.lf 9723959 9723959) (.lf 11469957 12166353)) (.spT (.lf 9695210 9695210) (.lf 11447576 12143973))) (.lf 20192118 20192118))) (.spC (.spT (.spC (.spT (.lf 9367710 9924515) (.lf 11419685 12110314)) (.spT (.lf 9349414 9900904) (.lf 11397381 12082434))) (.lf 20140921 20140921)) (.spT (.spC (.spT (.lf 9320134 9880809) (.lf 11361687 12055507)) (.spT (.lf 9301948 9851799) (.lf 11339518 12022253))) (.lf 20090686 20090686)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 9279326 9828289) (.lf 9270264 9823758)) (.lf 11311940 11993465)) (.spT (.spC (.spT (.lf 8484447 8484447) (.lf 9256660 9811474)) (.spT (.lf 8470689 8470689) (.lf 9247620 9793394))) (.lf 11284309 11971361))) (.lf 20041388 20041388)) (.spT (.spC (.spT (.spC (.spT (.lf 8456987 8456987) (.lf 9232157 9783010)) (.spT (.lf 8443341 8443341) (.lf 9218627 9769479))) (.lf 11259937 11938232)) (.spT (.spC (.spT (.lf 8429750 8429750) (.lf 9205132 9755239)) (.spT (.lf 8416215 8416215) (.lf 9191628 9741735))) (.lf 11237956 11910755))) (.lf 19993003 19993003))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8402734 8402734) (.lf 9183666 9729498)) (.spT (.lf 8389308 8389308) (.lf 9165782 9711614))) (.lf 11216033 11889281)) (.spT (.spC (.spT (.lf 8375936 8375936) (.lf 9147845 9698956)) (.spT (.lf 8362617 8362617) (.lf 9138929 9681124))) (.lf 11183174 11856422))) (.lf 19945510 19945510)) (.spT (.spC (.spT (.spC (.spT (.lf 8349352 8349352) (.lf 9130017 9674697)) (.spT (.lf 8336140 8336140) (.lf 9116669 9656899))) (.lf 11161380 11827958)) (.spT (.spC (.spT (.lf 8322981 8322981) (.lf 9103269 9648187)) (.spT (.lf 8309874 8309874) (.lf 9089947 9630425))) (.lf 11139537 11806115))) (.lf 19898887 19898887))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33272647 35754506) (.lf 33272647 35754506)) (.lf 37195623 39968072)) (.lf 37068923 39841372)) (.lf 36817242 39589691)) (.spC (.lf 36175081 38804828) (.lf 36175081 38804828))) (.spC (.spC (.lf 35547682 38141890) (.lf 35547682 38141890)) (.spC (.lf 34996555 37521872) (.spC (.lf 34876938 37368079) (.lf 34876938 37368079))))) (.spC (.spC (.spC (.spC (.lf 34629548 37106037) (.lf 34629548 37106037)) (.spC (.lf 34393744 36853389) (.lf 34393744 36853389))) (.spC (.spC (.lf 34175845 36602001) (.lf 34175845 36602001)) (.spC (.lf 33992909 36385804) (.lf 33992909 36385804)))) (.spC (.spC (.spC (.lf 33762797 36155719) (.lf 33762797 36155719)) (.spC (.lf 33598261 35958276) (.spT (.lf 30596467 30596467) (.lf 33565450 35892655)))) (.spC (.spC (.spT (.lf 30502992 30502992) (.lf 33467335 35794443)) (.spT (.lf 30411906 30411906) (.lf 33385708 35712816))) (.spC (.spT (.lf 30323128 30323128) (.lf 33304239 35631252)) (.spT (.lf 30236580 30236580) (.lf 33239255 35533776))))))) = true) :=
  ⟨c4_B0d_sub_5, c4_B0d_sub_6, c4_B0d_sub_7, c4_B0d_sub_8⟩
