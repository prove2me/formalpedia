-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P03_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:06.374558+00:00
-- url     : https://prove2.me/submissions/29f21aad-2cf7-4236-b771-5c14ffbadb70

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_106_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116389488 131378188) (.lf 136677563 154869645)) (.spT (.lf 116048835 129846816) (.lf 136277532 153269517))) (.spC (.spT (.lf 115936610 129475143) (.lf 136145744 151811554)) (.spT (.lf 115823501 128168683) (.lf 136012919 150483303)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_106_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 115823060 126837920) (.lf 136012400 149152455)) (.spT (.lf 115709951 125531466) (.lf 135879576 147824209))) (.spC (.spT (.lf 115709951 124871484) (.lf 135879576 146633448)) (.spT (.lf 115823060 123787615) (.lf 156201741 167354087)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_106_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 115932861 122716774) (.lf 156349821 166324547)) (.spT (.lf 115779916 121964513) (.lf 156502507 165082550))) (.spC (.spT (.lf 116006270 121389781) (.lf 157075156 164058754)) (.spT (.lf 116233066 120413775) (.lf 157115041 162898965)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_106_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116728034 119904041) (.lf 157689936 162204567)) (.spT (.lf 117070680 119305720) (.lf 157884312 161193395))) (.spC (.spT (.lf 117257203 118689073) (.lf 158768949 160470375)) (.spT (.lf 117871750 118222491) (.lf 159235002 159856091)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_106 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 116389488 131378188) (.lf 136677563 154869645)) (.spT (.lf 116048835 129846816) (.lf 136277532 153269517))) (.spC (.spT (.lf 115936610 129475143) (.lf 136145744 151811554)) (.spT (.lf 115823501 128168683) (.lf 136012919 150483303)))) (.spC (.spC (.spT (.lf 115823060 126837920) (.lf 136012400 149152455)) (.spT (.lf 115709951 125531466) (.lf 135879576 147824209))) (.spC (.spT (.lf 115709951 124871484) (.lf 135879576 146633448)) (.spT (.lf 115823060 123787615) (.lf 156201741 167354087))))) (.spC (.spC (.spC (.spT (.lf 115932861 122716774) (.lf 156349821 166324547)) (.spT (.lf 115779916 121964513) (.lf 156502507 165082550))) (.spC (.spT (.lf 116006270 121389781) (.lf 157075156 164058754)) (.spT (.lf 116233066 120413775) (.lf 157115041 162898965)))) (.spC (.spC (.spT (.lf 116728034 119904041) (.lf 157689936 162204567)) (.spT (.lf 117070680 119305720) (.lf 157884312 161193395))) (.spC (.spT (.lf 117257203 118689073) (.lf 158768949 160470375)) (.spT (.lf 117871750 118222491) (.lf 159235002 159856091)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B13_sub_106_p0 c4_B13_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B13_sub_106_p2 c4_B13_sub_106_p3))

private theorem c4_B13_sub_107_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 217660440 245531247) (.lf 217660440 245531247)) (.lf 298275418 338238472)) (.spT (.spC (.lf 217235322 241085221) (.lf 217023179 240236645)) (.lf 297692849 331599938))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_107_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 217023592 237106438) (.lf 216811655 236046752)) (.lf 297402700 325523457)) (.spT (.spC (.lf 217023592 233594263) (.spT (.lf 196677630 210916993) (.lf 217023592 232534577))) (.lf 297402700 320001804))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_107_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196863707 209093718) (.lf 217228918 230731754)) (.spT (.lf 197152364 208000473) (.lf 217547436 229245340))) (.lf 297975064 315079901)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_107_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197653780 206479367) (.lf 217865953 227755339)) (.spT (.lf 197923997 205361545) (.lf 218398893 226476282))) (.lf 299141307 311715132)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_107_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198405095 204215896) (.lf 218929760 225168158)) (.spT (.lf 198987497 203190625) (.lf 219572411 223989965))) (.lf 300601969 308121702)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_107_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199784954 202273554) (.lf 220215062 222918716)) (.spT (.lf 200567657 201329930) (.lf 221077805 222055974))) (.lf 302662904 305094954)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_107 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 217660440 245531247) (.lf 217660440 245531247)) (.lf 298275418 338238472)) (.spT (.spC (.lf 217235322 241085221) (.lf 217023179 240236645)) (.lf 297692849 331599938))) (.spC (.spT (.spC (.lf 217023592 237106438) (.lf 216811655 236046752)) (.lf 297402700 325523457)) (.spT (.spC (.lf 217023592 233594263) (.spT (.lf 196677630 210916993) (.lf 217023592 232534577))) (.lf 297402700 320001804)))) (.spC (.spC (.spT (.spC (.spT (.lf 196863707 209093718) (.lf 217228918 230731754)) (.spT (.lf 197152364 208000473) (.lf 217547436 229245340))) (.lf 297975064 315079901)) (.spT (.spC (.spT (.lf 197653780 206479367) (.lf 217865953 227755339)) (.spT (.lf 197923997 205361545) (.lf 218398893 226476282))) (.lf 299141307 311715132))) (.spC (.spT (.spC (.spT (.lf 198405095 204215896) (.lf 218929760 225168158)) (.spT (.lf 198987497 203190625) (.lf 219572411 223989965))) (.lf 300601969 308121702)) (.spT (.spC (.spT (.lf 199784954 202273554) (.lf 220215062 222918716)) (.spT (.lf 200567657 201329930) (.lf 221077805 222055974))) (.lf 302662904 305094954))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B13_sub_107_p0 c4_B13_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B13_sub_107_p2 c4_B13_sub_107_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B13_sub_107_p4 c4_B13_sub_107_p5)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 116389488 131378188) (.lf 136677563 154869645)) (.spT (.lf 116048835 129846816) (.lf 136277532 153269517))) (.spC (.spT (.lf 115936610 129475143) (.lf 136145744 151811554)) (.spT (.lf 115823501 128168683) (.lf 136012919 150483303)))) (.spC (.spC (.spT (.lf 115823060 126837920) (.lf 136012400 149152455)) (.spT (.lf 115709951 125531466) (.lf 135879576 147824209))) (.spC (.spT (.lf 115709951 124871484) (.lf 135879576 146633448)) (.spT (.lf 115823060 123787615) (.lf 156201741 167354087))))) (.spC (.spC (.spC (.spT (.lf 115932861 122716774) (.lf 156349821 166324547)) (.spT (.lf 115779916 121964513) (.lf 156502507 165082550))) (.spC (.spT (.lf 116006270 121389781) (.lf 157075156 164058754)) (.spT (.lf 116233066 120413775) (.lf 157115041 162898965)))) (.spC (.spC (.spT (.lf 116728034 119904041) (.lf 157689936 162204567)) (.spT (.lf 117070680 119305720) (.lf 157884312 161193395))) (.spC (.spT (.lf 117257203 118689073) (.lf 158768949 160470375)) (.spT (.lf 117871750 118222491) (.lf 159235002 159856091)))))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 217660440 245531247) (.lf 217660440 245531247)) (.lf 298275418 338238472)) (.spT (.spC (.lf 217235322 241085221) (.lf 217023179 240236645)) (.lf 297692849 331599938))) (.spC (.spT (.spC (.lf 217023592 237106438) (.lf 216811655 236046752)) (.lf 297402700 325523457)) (.spT (.spC (.lf 217023592 233594263) (.spT (.lf 196677630 210916993) (.lf 217023592 232534577))) (.lf 297402700 320001804)))) (.spC (.spC (.spT (.spC (.spT (.lf 196863707 209093718) (.lf 217228918 230731754)) (.spT (.lf 197152364 208000473) (.lf 217547436 229245340))) (.lf 297975064 315079901)) (.spT (.spC (.spT (.lf 197653780 206479367) (.lf 217865953 227755339)) (.spT (.lf 197923997 205361545) (.lf 218398893 226476282))) (.lf 299141307 311715132))) (.spC (.spT (.spC (.spT (.lf 198405095 204215896) (.lf 218929760 225168158)) (.spT (.lf 198987497 203190625) (.lf 219572411 223989965))) (.lf 300601969 308121702)) (.spT (.spC (.spT (.lf 199784954 202273554) (.lf 220215062 222918716)) (.spT (.lf 200567657 201329930) (.lf 221077805 222055974))) (.lf 302662904 305094954))))) = true) :=
  ⟨c4_B13_sub_106, c4_B13_sub_107⟩
