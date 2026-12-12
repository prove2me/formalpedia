-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:49.165143+00:00
-- url     : https://prove2.me/submissions/b9350179-407e-4d39-b4b1-0b32dbc9e21f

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

private theorem c4_B11_sub_85_p0 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109534988 141257730) (.lf 128628243 166380434)) (.spT (.lf 110718569 141365328) (.lf 130018136 166759495))) (.spC (.spT (.lf 111911487 141860029) (.lf 131418994 167014446)) (.spT (.lf 112711273 142079895) (.lf 132968137 167530827)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_85_p1 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 114299498 142430425) (.lf 134531823 167917899)) (.spT (.lf 115380985 142924450) (.lf 136117660 168446511))) (.spC (.spT (.lf 116856640 143267561) (.lf 137858525 169116034)) (.spT (.lf 118234125 144049405) (.lf 139483576 169657718)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_85 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 109534988 141257730) (.lf 128628243 166380434)) (.spT (.lf 110718569 141365328) (.lf 130018136 166759495))) (.spC (.spT (.lf 111911487 141860029) (.lf 131418994 167014446)) (.spT (.lf 112711273 142079895) (.lf 132968137 167530827)))) (.spC (.spC (.spT (.lf 114299498 142430425) (.lf 134531823 167917899)) (.spT (.lf 115380985 142924450) (.lf 136117660 168446511))) (.spC (.spT (.lf 116856640 143267561) (.lf 137858525 169116034)) (.spT (.lf 118234125 144049405) (.lf 139483576 169657718))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B11_sub_85_p0 c4_B11_sub_85_p1)

theorem c4_B11_sub_86 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 206198920 266480307) (.lf 244383906 316598101)) (.spT (.lf 211496521 268593311) (.lf 250662544 318529989))) (.spC (.spT (.lf 216926419 270523275) (.lf 257097978 320737724)) (.spT (.lf 222209874 271980985) (.lf 263970894 323537800)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_87 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 399569989 516908560) (.lf 399569989 516908560)) (.lf 550105659 713905856)) (.spT (.spC (.lf 423149031 525031430) (.lf 423149031 525031430)) (.lf 579870895 724851806))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_88 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 696683652 909824231) (.lf 767926867 1005815090)) (.lf 787932978 1011970816)) (.lf 1076112169 1394993791)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_89 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1344950755 1759099420) (.lf 1597847478 2109706241)) (.spT (.lf 1951787413 2602429682) (.lf 2058525787 2758725159))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_91_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15770355 18988701) (.lf 18519316 22316391)) (.spT (.lf 15754984 18955845) (.lf 18501266 22280291))) (.lf 29311767 35331182)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15747277 19052071) (.lf 18492215 22230420)) (.spT (.lf 15731928 19019121) (.lf 18474191 22194373))) (.lf 29175659 35111833)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p2 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15724198 18981921) (.lf 18465113 22155612)) (.spT (.lf 15708872 18940021) (.lf 18447116 22110620))) (.lf 29225976 35102225)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p3 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15693517 18908289) (.lf 18429084 22075788)) (.spT (.lf 15750139 18803534) (.lf 18411122 22039864))) (.lf 29168950 34973280)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p4 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15670662 18829681) (.lf 18402246 21992567)) (.spT (.lf 15655389 18796892) (.lf 18384310 21956695))) (.lf 29126472 34685758)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p5 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15647718 18751829) (.lf 18375302 21910084)) (.spT (.lf 15632467 18719088) (.lf 18357393 21874265))) (.lf 29083827 34745877)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p6 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15624797 18690997) (.lf 18348385 21844626)) (.spT (.lf 15609568 18658304) (.lf 18330502 21808859))) (.lf 29041223 34458757)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p7 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15601920 18612432) (.lf 18321521 21761444)) (.spT (.lf 15586714 18579787) (.lf 18303664 21725729))) (.lf 28998703 34449459)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p8 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15579154 18540713) (.lf 18294786 21685129)) (.spT (.lf 15579154 18505050) (.lf 18294786 21649467))) (.lf 28956388 34336798)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p9 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15563925 18476007) (.lf 18276902 21617350)) (.spT (.lf 15548763 18443457) (.lf 18259097 21581740))) (.lf 28913992 34131705)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p10 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15541137 18408695) (.lf 18250143 21545438)) (.spT (.lf 15525990 18376177) (.lf 18232355 21509863))) (.lf 28885728 34056454)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p11 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15518409 18342650) (.lf 18223452 21474806)) (.spT (.lf 15510842 18308637) (.lf 18214567 21439265))) (.lf 28857547 33946960)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p12 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15503306 18272010) (.lf 18205717 21401118)) (.spT (.lf 15495750 18238046) (.lf 18196845 21365629))) (.lf 28815412 33846190)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p13 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15480607 18211671) (.lf 18179061 21336197)) (.spT (.lf 15480607 18176234) (.lf 18179061 21300760))) (.lf 28773223 33745329)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p14 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15465493 18140550) (.lf 18161313 21262026)) (.spT (.lf 15450419 18108190) (.lf 18143612 21226624))) (.lf 28745131 33659043)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_91_p15 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15450397 18078842) (.lf 18143586 21197270)) (.spT (.lf 15450397 18043474) (.lf 18143586 21161903))) (.lf 28717073 33470011)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_91 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15770355 18988701) (.lf 18519316 22316391)) (.spT (.lf 15754984 18955845) (.lf 18501266 22280291))) (.lf 29311767 35331182)) (.spT (.spC (.spT (.lf 15747277 19052071) (.lf 18492215 22230420)) (.spT (.lf 15731928 19019121) (.lf 18474191 22194373))) (.lf 29175659 35111833))) (.spC (.spT (.spC (.spT (.lf 15724198 18981921) (.lf 18465113 22155612)) (.spT (.lf 15708872 18940021) (.lf 18447116 22110620))) (.lf 29225976 35102225)) (.spT (.spC (.spT (.lf 15693517 18908289) (.lf 18429084 22075788)) (.spT (.lf 15750139 18803534) (.lf 18411122 22039864))) (.lf 29168950 34973280)))) (.spC (.spC (.spT (.spC (.spT (.lf 15670662 18829681) (.lf 18402246 21992567)) (.spT (.lf 15655389 18796892) (.lf 18384310 21956695))) (.lf 29126472 34685758)) (.spT (.spC (.spT (.lf 15647718 18751829) (.lf 18375302 21910084)) (.spT (.lf 15632467 18719088) (.lf 18357393 21874265))) (.lf 29083827 34745877))) (.spC (.spT (.spC (.spT (.lf 15624797 18690997) (.lf 18348385 21844626)) (.spT (.lf 15609568 18658304) (.lf 18330502 21808859))) (.lf 29041223 34458757)) (.spT (.spC (.spT (.lf 15601920 18612432) (.lf 18321521 21761444)) (.spT (.lf 15586714 18579787) (.lf 18303664 21725729))) (.lf 28998703 34449459))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15579154 18540713) (.lf 18294786 21685129)) (.spT (.lf 15579154 18505050) (.lf 18294786 21649467))) (.lf 28956388 34336798)) (.spT (.spC (.spT (.lf 15563925 18476007) (.lf 18276902 21617350)) (.spT (.lf 15548763 18443457) (.lf 18259097 21581740))) (.lf 28913992 34131705))) (.spC (.spT (.spC (.spT (.lf 15541137 18408695) (.lf 18250143 21545438)) (.spT (.lf 15525990 18376177) (.lf 18232355 21509863))) (.lf 28885728 34056454)) (.spT (.spC (.spT (.lf 15518409 18342650) (.lf 18223452 21474806)) (.spT (.lf 15510842 18308637) (.lf 18214567 21439265))) (.lf 28857547 33946960)))) (.spC (.spC (.spT (.spC (.spT (.lf 15503306 18272010) (.lf 18205717 21401118)) (.spT (.lf 15495750 18238046) (.lf 18196845 21365629))) (.lf 28815412 33846190)) (.spT (.spC (.spT (.lf 15480607 18211671) (.lf 18179061 21336197)) (.spT (.lf 15480607 18176234) (.lf 18179061 21300760))) (.lf 28773223 33745329))) (.spC (.spT (.spC (.spT (.lf 15465493 18140550) (.lf 18161313 21262026)) (.spT (.lf 15450419 18108190) (.lf 18143612 21226624))) (.lf 28745131 33659043)) (.spT (.spC (.spT (.lf 15450397 18078842) (.lf 18143586 21197270)) (.spT (.lf 15450397 18043474) (.lf 18143586 21161903))) (.lf 28717073 33470011)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p0 c4_B11_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p2 c4_B11_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p4 c4_B11_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p6 c4_B11_sub_91_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p8 c4_B11_sub_91_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p10 c4_B11_sub_91_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p12 c4_B11_sub_91_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B11_sub_91_p14 c4_B11_sub_91_p15))))

private theorem c4_B11_sub_92_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15428115 18011239) (.lf 18117420 21125171)) (.spT (.lf 15420597 17986269) (.lf 18108591 21098683))) (.lf 28675659 33371383)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15413056 17949211) (.lf 18099736 21060103)) (.spT (.lf 15398034 17916961) (.lf 18082095 21024821))) (.lf 28647669 33285541)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p2 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15398012 17893460) (.lf 18082069 21001315)) (.spT (.lf 15383004 17861241) (.lf 18064445 20966068))) (.lf 28619706 33188385)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p3 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15382982 17834541) (.lf 18064419 20939363)) (.spT (.lf 15382982 17869892) (.lf 18064419 20904150))) (.lf 28500714 33102711)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p4 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15367967 17834360) (.lf 18046787 20865656)) (.spT (.lf 15423415 17802136) (.lf 18029197 20830477))) (.lf 28472895 33017131)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p5 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15352966 17781245) (.lf 18029171 20809582)) (.spT (.lf 15408360 17749052) (.lf 18011599 20774438))) (.lf 28535982 32840745)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p6 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15337980 17725161) (.lf 18011573 20750543)) (.spT (.lf 15393320 17693000) (.lf 17994018 20715432))) (.lf 28508128 32846211)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p7 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15324273 17666090) (.lf 17995476 20688767)) (.spT (.lf 15316786 17641193) (.lf 17986685 20662394))) (.lf 28480302 32670170)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p8 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15379614 17604559) (.lf 17977996 20624301)) (.spT (.lf 15372101 17570904) (.lf 17969214 20589170))) (.lf 28407331 32585282)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p9 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15364599 17551277) (.lf 17960444 20568071)) (.spT (.lf 15364599 17524942) (.lf 17960444 20541736))) (.lf 28393467 32514436)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p10 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15349612 17562655) (.lf 17942926 20506417)) (.spT (.lf 15349612 17536359) (.lf 17942926 20480120))) (.lf 28397134 32426534)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p11 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15264601 17500609) (.lf 17925403 20441495)) (.spT (.lf 15334622 17483086) (.lf 17925403 20423973))) (.lf 28338072 32310596)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p12 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15327117 17456346) (.lf 17916629 20395793)) (.spT (.lf 15319629 17431524) (.lf 17907877 20369535))) (.lf 28310364 32225642)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p13 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15248423 17401909) (.lf 17906405 20339679)) (.spT (.lf 15240992 17377162) (.lf 17897678 20313500))) (.lf 28341671 32155025)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p14 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15233561 17348744) (.lf 17888952 20283650)) (.spT (.lf 15226133 17324009) (.lf 17880230 20257484))) (.lf 28327852 32039406)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_92_p15 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15226104 17295919) (.lf 17880196 20229388)) (.spT (.lf 15226104 17269778) (.lf 17880196 20203248))) (.lf 28300188 31954740)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_92 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15428115 18011239) (.lf 18117420 21125171)) (.spT (.lf 15420597 17986269) (.lf 18108591 21098683))) (.lf 28675659 33371383)) (.spT (.spC (.spT (.lf 15413056 17949211) (.lf 18099736 21060103)) (.spT (.lf 15398034 17916961) (.lf 18082095 21024821))) (.lf 28647669 33285541))) (.spC (.spT (.spC (.spT (.lf 15398012 17893460) (.lf 18082069 21001315)) (.spT (.lf 15383004 17861241) (.lf 18064445 20966068))) (.lf 28619706 33188385)) (.spT (.spC (.spT (.lf 15382982 17834541) (.lf 18064419 20939363)) (.spT (.lf 15382982 17869892) (.lf 18064419 20904150))) (.lf 28500714 33102711)))) (.spC (.spC (.spT (.spC (.spT (.lf 15367967 17834360) (.lf 18046787 20865656)) (.spT (.lf 15423415 17802136) (.lf 18029197 20830477))) (.lf 28472895 33017131)) (.spT (.spC (.spT (.lf 15352966 17781245) (.lf 18029171 20809582)) (.spT (.lf 15408360 17749052) (.lf 18011599 20774438))) (.lf 28535982 32840745))) (.spC (.spT (.spC (.spT (.lf 15337980 17725161) (.lf 18011573 20750543)) (.spT (.lf 15393320 17693000) (.lf 17994018 20715432))) (.lf 28508128 32846211)) (.spT (.spC (.spT (.lf 15324273 17666090) (.lf 17995476 20688767)) (.spT (.lf 15316786 17641193) (.lf 17986685 20662394))) (.lf 28480302 32670170))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15379614 17604559) (.lf 17977996 20624301)) (.spT (.lf 15372101 17570904) (.lf 17969214 20589170))) (.lf 28407331 32585282)) (.spT (.spC (.spT (.lf 15364599 17551277) (.lf 17960444 20568071)) (.spT (.lf 15364599 17524942) (.lf 17960444 20541736))) (.lf 28393467 32514436))) (.spC (.spT (.spC (.spT (.lf 15349612 17562655) (.lf 17942926 20506417)) (.spT (.lf 15349612 17536359) (.lf 17942926 20480120))) (.lf 28397134 32426534)) (.spT (.spC (.spT (.lf 15264601 17500609) (.lf 17925403 20441495)) (.spT (.lf 15334622 17483086) (.lf 17925403 20423973))) (.lf 28338072 32310596)))) (.spC (.spC (.spT (.spC (.spT (.lf 15327117 17456346) (.lf 17916629 20395793)) (.spT (.lf 15319629 17431524) (.lf 17907877 20369535))) (.lf 28310364 32225642)) (.spT (.spC (.spT (.lf 15248423 17401909) (.lf 17906405 20339679)) (.spT (.lf 15240992 17377162) (.lf 17897678 20313500))) (.lf 28341671 32155025))) (.spC (.spT (.spC (.spT (.lf 15233561 17348744) (.lf 17888952 20283650)) (.spT (.lf 15226133 17324009) (.lf 17880230 20257484))) (.lf 28327852 32039406)) (.spT (.spC (.spT (.lf 15226104 17295919) (.lf 17880196 20229388)) (.spT (.lf 15226104 17269778) (.lf 17880196 20203248))) (.lf 28300188 31954740)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p0 c4_B11_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p2 c4_B11_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p4 c4_B11_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p6 c4_B11_sub_92_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p8 c4_B11_sub_92_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p10 c4_B11_sub_92_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p12 c4_B11_sub_92_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B11_sub_92_p14 c4_B11_sub_92_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 109534988 141257730) (.lf 128628243 166380434)) (.spT (.lf 110718569 141365328) (.lf 130018136 166759495))) (.spC (.spT (.lf 111911487 141860029) (.lf 131418994 167014446)) (.spT (.lf 112711273 142079895) (.lf 132968137 167530827)))) (.spC (.spC (.spT (.lf 114299498 142430425) (.lf 134531823 167917899)) (.spT (.lf 115380985 142924450) (.lf 136117660 168446511))) (.spC (.spT (.lf 116856640 143267561) (.lf 137858525 169116034)) (.spT (.lf 118234125 144049405) (.lf 139483576 169657718))))) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 206198920 266480307) (.lf 244383906 316598101)) (.spT (.lf 211496521 268593311) (.lf 250662544 318529989))) (.spC (.spT (.lf 216926419 270523275) (.lf 257097978 320737724)) (.spT (.lf 222209874 271980985) (.lf 263970894 323537800)))) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 399569989 516908560) (.lf 399569989 516908560)) (.lf 550105659 713905856)) (.spT (.spC (.lf 423149031 525031430) (.lf 423149031 525031430)) (.lf 579870895 724851806))) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 696683652 909824231) (.lf 767926867 1005815090)) (.lf 787932978 1011970816)) (.lf 1076112169 1394993791)) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1344950755 1759099420) (.lf 1597847478 2109706241)) (.spT (.lf 1951787413 2602429682) (.lf 2058525787 2758725159))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15770355 18988701) (.lf 18519316 22316391)) (.spT (.lf 15754984 18955845) (.lf 18501266 22280291))) (.lf 29311767 35331182)) (.spT (.spC (.spT (.lf 15747277 19052071) (.lf 18492215 22230420)) (.spT (.lf 15731928 19019121) (.lf 18474191 22194373))) (.lf 29175659 35111833))) (.spC (.spT (.spC (.spT (.lf 15724198 18981921) (.lf 18465113 22155612)) (.spT (.lf 15708872 18940021) (.lf 18447116 22110620))) (.lf 29225976 35102225)) (.spT (.spC (.spT (.lf 15693517 18908289) (.lf 18429084 22075788)) (.spT (.lf 15750139 18803534) (.lf 18411122 22039864))) (.lf 29168950 34973280)))) (.spC (.spC (.spT (.spC (.spT (.lf 15670662 18829681) (.lf 18402246 21992567)) (.spT (.lf 15655389 18796892) (.lf 18384310 21956695))) (.lf 29126472 34685758)) (.spT (.spC (.spT (.lf 15647718 18751829) (.lf 18375302 21910084)) (.spT (.lf 15632467 18719088) (.lf 18357393 21874265))) (.lf 29083827 34745877))) (.spC (.spT (.spC (.spT (.lf 15624797 18690997) (.lf 18348385 21844626)) (.spT (.lf 15609568 18658304) (.lf 18330502 21808859))) (.lf 29041223 34458757)) (.spT (.spC (.spT (.lf 15601920 18612432) (.lf 18321521 21761444)) (.spT (.lf 15586714 18579787) (.lf 18303664 21725729))) (.lf 28998703 34449459))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15579154 18540713) (.lf 18294786 21685129)) (.spT (.lf 15579154 18505050) (.lf 18294786 21649467))) (.lf 28956388 34336798)) (.spT (.spC (.spT (.lf 15563925 18476007) (.lf 18276902 21617350)) (.spT (.lf 15548763 18443457) (.lf 18259097 21581740))) (.lf 28913992 34131705))) (.spC (.spT (.spC (.spT (.lf 15541137 18408695) (.lf 18250143 21545438)) (.spT (.lf 15525990 18376177) (.lf 18232355 21509863))) (.lf 28885728 34056454)) (.spT (.spC (.spT (.lf 15518409 18342650) (.lf 18223452 21474806)) (.spT (.lf 15510842 18308637) (.lf 18214567 21439265))) (.lf 28857547 33946960)))) (.spC (.spC (.spT (.spC (.spT (.lf 15503306 18272010) (.lf 18205717 21401118)) (.spT (.lf 15495750 18238046) (.lf 18196845 21365629))) (.lf 28815412 33846190)) (.spT (.spC (.spT (.lf 15480607 18211671) (.lf 18179061 21336197)) (.spT (.lf 15480607 18176234) (.lf 18179061 21300760))) (.lf 28773223 33745329))) (.spC (.spT (.spC (.spT (.lf 15465493 18140550) (.lf 18161313 21262026)) (.spT (.lf 15450419 18108190) (.lf 18143612 21226624))) (.lf 28745131 33659043)) (.spT (.spC (.spT (.lf 15450397 18078842) (.lf 18143586 21197270)) (.spT (.lf 15450397 18043474) (.lf 18143586 21161903))) (.lf 28717073 33470011)))))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15428115 18011239) (.lf 18117420 21125171)) (.spT (.lf 15420597 17986269) (.lf 18108591 21098683))) (.lf 28675659 33371383)) (.spT (.spC (.spT (.lf 15413056 17949211) (.lf 18099736 21060103)) (.spT (.lf 15398034 17916961) (.lf 18082095 21024821))) (.lf 28647669 33285541))) (.spC (.spT (.spC (.spT (.lf 15398012 17893460) (.lf 18082069 21001315)) (.spT (.lf 15383004 17861241) (.lf 18064445 20966068))) (.lf 28619706 33188385)) (.spT (.spC (.spT (.lf 15382982 17834541) (.lf 18064419 20939363)) (.spT (.lf 15382982 17869892) (.lf 18064419 20904150))) (.lf 28500714 33102711)))) (.spC (.spC (.spT (.spC (.spT (.lf 15367967 17834360) (.lf 18046787 20865656)) (.spT (.lf 15423415 17802136) (.lf 18029197 20830477))) (.lf 28472895 33017131)) (.spT (.spC (.spT (.lf 15352966 17781245) (.lf 18029171 20809582)) (.spT (.lf 15408360 17749052) (.lf 18011599 20774438))) (.lf 28535982 32840745))) (.spC (.spT (.spC (.spT (.lf 15337980 17725161) (.lf 18011573 20750543)) (.spT (.lf 15393320 17693000) (.lf 17994018 20715432))) (.lf 28508128 32846211)) (.spT (.spC (.spT (.lf 15324273 17666090) (.lf 17995476 20688767)) (.spT (.lf 15316786 17641193) (.lf 17986685 20662394))) (.lf 28480302 32670170))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15379614 17604559) (.lf 17977996 20624301)) (.spT (.lf 15372101 17570904) (.lf 17969214 20589170))) (.lf 28407331 32585282)) (.spT (.spC (.spT (.lf 15364599 17551277) (.lf 17960444 20568071)) (.spT (.lf 15364599 17524942) (.lf 17960444 20541736))) (.lf 28393467 32514436))) (.spC (.spT (.spC (.spT (.lf 15349612 17562655) (.lf 17942926 20506417)) (.spT (.lf 15349612 17536359) (.lf 17942926 20480120))) (.lf 28397134 32426534)) (.spT (.spC (.spT (.lf 15264601 17500609) (.lf 17925403 20441495)) (.spT (.lf 15334622 17483086) (.lf 17925403 20423973))) (.lf 28338072 32310596)))) (.spC (.spC (.spT (.spC (.spT (.lf 15327117 17456346) (.lf 17916629 20395793)) (.spT (.lf 15319629 17431524) (.lf 17907877 20369535))) (.lf 28310364 32225642)) (.spT (.spC (.spT (.lf 15248423 17401909) (.lf 17906405 20339679)) (.spT (.lf 15240992 17377162) (.lf 17897678 20313500))) (.lf 28341671 32155025))) (.spC (.spT (.spC (.spT (.lf 15233561 17348744) (.lf 17888952 20283650)) (.spT (.lf 15226133 17324009) (.lf 17880230 20257484))) (.lf 28327852 32039406)) (.spT (.spC (.spT (.lf 15226104 17295919) (.lf 17880196 20229388)) (.spT (.lf 15226104 17269778) (.lf 17880196 20203248))) (.lf 28300188 31954740)))))) = true) :=
  ⟨c4_B11_sub_85, c4_B11_sub_86, c4_B11_sub_87, c4_B11_sub_88, c4_B11_sub_89, c4_B11_bot_s2_0, c4_B11_sub_91, c4_B11_sub_92⟩
