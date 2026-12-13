-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:15.594109+00:00
-- url     : https://prove2.me/submissions/567f6e1b-4739-4829-9124-eec1f8dad3c9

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_77_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15483114 15483114) (.lf 16680011 19024272)) (.spT (.lf 15457224 15457224) (.lf 16663745 18999874))) (.lf 26413446 30128014)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15431504 15431504) (.lf 16639347 18969342)) (.spT (.lf 15405953 15405953) (.lf 16614985 18936859))) (.lf 26374774 30056827)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15380570 15380570) (.lf 16598776 18913887)) (.spT (.lf 15355352 15355352) (.lf 16582566 18889573))) (.lf 26323311 30004052)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15330299 15330299) (.lf 16558299 18853829)) (.spT (.lf 14079761 15987775) (.lf 16534031 18829562))) (.lf 26271948 29930444)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14059109 15961111) (.lf 16509780 18798729)) (.spT (.lf 14045353 15939656) (.lf 16493625 18774498))) (.lf 26233413 29953494)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14024789 15980252) (.lf 16469477 18746610)) (.spT (.lf 14011052 15886429) (.lf 16453346 18714348))) (.lf 26195004 29893108)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13997423 15933986) (.lf 16437341 18694946)) (.spT (.lf 13983714 15904492) (.lf 16421242 18662747))) (.lf 26143892 29736434)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13963250 15877863) (.lf 16397211 18632082)) (.spT (.lf 13899198 15797736) (.lf 16397211 18616006))) (.lf 26105632 29686803)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p8 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13933819 15773967) (.lf 16362650 18586298)) (.spT (.lf 13913428 15809979) (.lf 16338705 18554371))) (.lf 26138103 29697382)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p9 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13836083 15721177) (.lf 16322753 18526650)) (.spT (.lf 13822572 15700006) (.lf 16306813 18502739))) (.lf 26099833 29637406)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p10 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13809109 15677499) (.lf 16290931 18477503)) (.spT (.lf 13788871 15657727) (.lf 16267055 18453628))) (.lf 26061675 29587932)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p11 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13775419 15632850) (.lf 16251185 18426023)) (.spT (.lf 13755210 15605161) (.lf 16227345 18394236))) (.lf 26023518 29528132)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p12 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13741816 15588625) (.lf 16211544 18374984)) (.spT (.lf 13791635 15575489) (.lf 16195681 18359122))) (.lf 26013966 29537884)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p13 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13776861 15551469) (.lf 16178332 18332120)) (.spT (.lf 13763400 15530475) (.lf 16162525 18308409))) (.lf 25988587 29460338)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p14 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13741799 15497763) (.lf 16137158 18271337)) (.spT (.lf 13672090 15483373) (.lf 16129286 18255594))) (.lf 25950542 29441881)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_77_p15 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13714985 15459959) (.lf 16105671 18228121)) (.spT (.lf 13638747 15439080) (.lf 16089951 18204540))) (.lf 25953613 29382310)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_77 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15483114 15483114) (.lf 16680011 19024272)) (.spT (.lf 15457224 15457224) (.lf 16663745 18999874))) (.lf 26413446 30128014)) (.spT (.spC (.spT (.lf 15431504 15431504) (.lf 16639347 18969342)) (.spT (.lf 15405953 15405953) (.lf 16614985 18936859))) (.lf 26374774 30056827))) (.spC (.spT (.spC (.spT (.lf 15380570 15380570) (.lf 16598776 18913887)) (.spT (.lf 15355352 15355352) (.lf 16582566 18889573))) (.lf 26323311 30004052)) (.spT (.spC (.spT (.lf 15330299 15330299) (.lf 16558299 18853829)) (.spT (.lf 14079761 15987775) (.lf 16534031 18829562))) (.lf 26271948 29930444)))) (.spC (.spC (.spT (.spC (.spT (.lf 14059109 15961111) (.lf 16509780 18798729)) (.spT (.lf 14045353 15939656) (.lf 16493625 18774498))) (.lf 26233413 29953494)) (.spT (.spC (.spT (.lf 14024789 15980252) (.lf 16469477 18746610)) (.spT (.lf 14011052 15886429) (.lf 16453346 18714348))) (.lf 26195004 29893108))) (.spC (.spT (.spC (.spT (.lf 13997423 15933986) (.lf 16437341 18694946)) (.spT (.lf 13983714 15904492) (.lf 16421242 18662747))) (.lf 26143892 29736434)) (.spT (.spC (.spT (.lf 13963250 15877863) (.lf 16397211 18632082)) (.spT (.lf 13899198 15797736) (.lf 16397211 18616006))) (.lf 26105632 29686803))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13933819 15773967) (.lf 16362650 18586298)) (.spT (.lf 13913428 15809979) (.lf 16338705 18554371))) (.lf 26138103 29697382)) (.spT (.spC (.spT (.lf 13836083 15721177) (.lf 16322753 18526650)) (.spT (.lf 13822572 15700006) (.lf 16306813 18502739))) (.lf 26099833 29637406))) (.spC (.spT (.spC (.spT (.lf 13809109 15677499) (.lf 16290931 18477503)) (.spT (.lf 13788871 15657727) (.lf 16267055 18453628))) (.lf 26061675 29587932)) (.spT (.spC (.spT (.lf 13775419 15632850) (.lf 16251185 18426023)) (.spT (.lf 13755210 15605161) (.lf 16227345 18394236))) (.lf 26023518 29528132)))) (.spC (.spC (.spT (.spC (.spT (.lf 13741816 15588625) (.lf 16211544 18374984)) (.spT (.lf 13791635 15575489) (.lf 16195681 18359122))) (.lf 26013966 29537884)) (.spT (.spC (.spT (.lf 13776861 15551469) (.lf 16178332 18332120)) (.spT (.lf 13763400 15530475) (.lf 16162525 18308409))) (.lf 25988587 29460338))) (.spC (.spT (.spC (.spT (.lf 13741799 15497763) (.lf 16137158 18271337)) (.spT (.lf 13672090 15483373) (.lf 16129286 18255594))) (.lf 25950542 29441881)) (.spT (.spC (.spT (.lf 13714985 15459959) (.lf 16105671 18228121)) (.spT (.lf 13638747 15439080) (.lf 16089951 18204540))) (.lf 25953613 29382310)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p0 c4_B3_sub_77_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p2 c4_B3_sub_77_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p4 c4_B3_sub_77_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p6 c4_B3_sub_77_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p8 c4_B3_sub_77_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p10 c4_B3_sub_77_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p12 c4_B3_sub_77_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B3_sub_77_p14 c4_B3_sub_77_p15))))

private theorem c4_B3_sub_78_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13626189 15418587) (.lf 16075135 18181501)) (.spT (.lf 13612882 15397738) (.lf 16059437 18157954))) (.lf 25917054 29335676)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13599594 15380910) (.lf 16043761 18138432)) (.spT (.lf 13523697 15297482) (.lf 16028086 18114919))) (.lf 25879108 29276276)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13564921 15283020) (.lf 16002856 18096022)) (.spT (.lf 13495823 15253167) (.lf 15995050 18064797))) (.lf 25882162 29268134)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13545060 15238837) (.lf 15979426 18047720)) (.spT (.lf 13531846 15218193) (.lf 15963836 18024336))) (.lf 25844267 29219064)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13516938 15191956) (.lf 15946249 17995007)) (.spT (.lf 13441547 15116928) (.lf 15930722 17979480))) (.lf 25847152 29200499)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13428427 15099947) (.lf 15915172 17959705)) (.spT (.lf 13415338 15079467) (.lf 15899660 17936437))) (.lf 25821923 29154259)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13395693 15058873) (.lf 15876377 17911659)) (.spT (.lf 13389159 15037031) (.lf 15868633 17888426))) (.lf 25784111 29105310)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13369562 15021499) (.lf 15845407 17868721)) (.spT (.lf 13363034 14999679) (.lf 15837670 17845510))) (.lf 25758943 29059182)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p8 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13359314 14979075) (.lf 15833261 17824115)) (.spT (.lf 13333373 14969228) (.lf 15802517 17808742))) (.lf 25721165 29010248)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p9 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13323899 14943172) (.lf 15791288 17780668)) (.spT (.lf 13317390 14929129) (.lf 15783573 17765240))) (.lf 25764526 28961501)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p10 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13300863 14905374) (.lf 15763985 17737965)) (.spT (.lf 13287924 14885127) (.lf 15748651 17714963))) (.lf 25739390 28915556)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p11 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13274947 14875883) (.lf 15733271 17702956)) (.spT (.lf 13262022 14855657) (.lf 15717951 17679976))) (.lf 25633391 28869631)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p12 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13246101 14842290) (.lf 15699083 17663219)) (.spT (.lf 13233128 14814300) (.lf 15683707 17632466))) (.lf 25676806 28902105)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p13 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13229782 14801496) (.lf 15679742 17618950)) (.spT (.lf 13216888 14781319) (.lf 15664459 17596026))) (.lf 25651744 28866323)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p14 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13203987 14772143) (.lf 15649170 17584103)) (.spT (.lf 13191105 14751985) (.lf 15633902 17561202))) (.lf 25626705 28820498)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_78_p15 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13178223 14730303) (.lf 15618635 17536777)) (.spT (.lf 13165360 14717797) (.lf 15603389 17521531))) (.lf 25589185 28771965)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_78 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13626189 15418587) (.lf 16075135 18181501)) (.spT (.lf 13612882 15397738) (.lf 16059437 18157954))) (.lf 25917054 29335676)) (.spT (.spC (.spT (.lf 13599594 15380910) (.lf 16043761 18138432)) (.spT (.lf 13523697 15297482) (.lf 16028086 18114919))) (.lf 25879108 29276276))) (.spC (.spT (.spC (.spT (.lf 13564921 15283020) (.lf 16002856 18096022)) (.spT (.lf 13495823 15253167) (.lf 15995050 18064797))) (.lf 25882162 29268134)) (.spT (.spC (.spT (.lf 13545060 15238837) (.lf 15979426 18047720)) (.spT (.lf 13531846 15218193) (.lf 15963836 18024336))) (.lf 25844267 29219064)))) (.spC (.spC (.spT (.spC (.spT (.lf 13516938 15191956) (.lf 15946249 17995007)) (.spT (.lf 13441547 15116928) (.lf 15930722 17979480))) (.lf 25847152 29200499)) (.spT (.spC (.spT (.lf 13428427 15099947) (.lf 15915172 17959705)) (.spT (.lf 13415338 15079467) (.lf 15899660 17936437))) (.lf 25821923 29154259))) (.spC (.spT (.spC (.spT (.lf 13395693 15058873) (.lf 15876377 17911659)) (.spT (.lf 13389159 15037031) (.lf 15868633 17888426))) (.lf 25784111 29105310)) (.spT (.spC (.spT (.lf 13369562 15021499) (.lf 15845407 17868721)) (.spT (.lf 13363034 14999679) (.lf 15837670 17845510))) (.lf 25758943 29059182))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13359314 14979075) (.lf 15833261 17824115)) (.spT (.lf 13333373 14969228) (.lf 15802517 17808742))) (.lf 25721165 29010248)) (.spT (.spC (.spT (.lf 13323899 14943172) (.lf 15791288 17780668)) (.spT (.lf 13317390 14929129) (.lf 15783573 17765240))) (.lf 25764526 28961501))) (.spC (.spT (.spC (.spT (.lf 13300863 14905374) (.lf 15763985 17737965)) (.spT (.lf 13287924 14885127) (.lf 15748651 17714963))) (.lf 25739390 28915556)) (.spT (.spC (.spT (.lf 13274947 14875883) (.lf 15733271 17702956)) (.spT (.lf 13262022 14855657) (.lf 15717951 17679976))) (.lf 25633391 28869631)))) (.spC (.spC (.spT (.spC (.spT (.lf 13246101 14842290) (.lf 15699083 17663219)) (.spT (.lf 13233128 14814300) (.lf 15683707 17632466))) (.lf 25676806 28902105)) (.spT (.spC (.spT (.lf 13229782 14801496) (.lf 15679742 17618950)) (.spT (.lf 13216888 14781319) (.lf 15664459 17596026))) (.lf 25651744 28866323))) (.spC (.spT (.spC (.spT (.lf 13203987 14772143) (.lf 15649170 17584103)) (.spT (.lf 13191105 14751985) (.lf 15633902 17561202))) (.lf 25626705 28820498)) (.spT (.spC (.spT (.lf 13178223 14730303) (.lf 15618635 17536777)) (.spT (.lf 13165360 14717797) (.lf 15603389 17521531))) (.lf 25589185 28771965)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p0 c4_B3_sub_78_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p2 c4_B3_sub_78_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p4 c4_B3_sub_78_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p6 c4_B3_sub_78_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p8 c4_B3_sub_78_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p10 c4_B3_sub_78_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p12 c4_B3_sub_78_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B3_sub_78_p14 c4_B3_sub_78_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15483114 15483114) (.lf 16680011 19024272)) (.spT (.lf 15457224 15457224) (.lf 16663745 18999874))) (.lf 26413446 30128014)) (.spT (.spC (.spT (.lf 15431504 15431504) (.lf 16639347 18969342)) (.spT (.lf 15405953 15405953) (.lf 16614985 18936859))) (.lf 26374774 30056827))) (.spC (.spT (.spC (.spT (.lf 15380570 15380570) (.lf 16598776 18913887)) (.spT (.lf 15355352 15355352) (.lf 16582566 18889573))) (.lf 26323311 30004052)) (.spT (.spC (.spT (.lf 15330299 15330299) (.lf 16558299 18853829)) (.spT (.lf 14079761 15987775) (.lf 16534031 18829562))) (.lf 26271948 29930444)))) (.spC (.spC (.spT (.spC (.spT (.lf 14059109 15961111) (.lf 16509780 18798729)) (.spT (.lf 14045353 15939656) (.lf 16493625 18774498))) (.lf 26233413 29953494)) (.spT (.spC (.spT (.lf 14024789 15980252) (.lf 16469477 18746610)) (.spT (.lf 14011052 15886429) (.lf 16453346 18714348))) (.lf 26195004 29893108))) (.spC (.spT (.spC (.spT (.lf 13997423 15933986) (.lf 16437341 18694946)) (.spT (.lf 13983714 15904492) (.lf 16421242 18662747))) (.lf 26143892 29736434)) (.spT (.spC (.spT (.lf 13963250 15877863) (.lf 16397211 18632082)) (.spT (.lf 13899198 15797736) (.lf 16397211 18616006))) (.lf 26105632 29686803))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13933819 15773967) (.lf 16362650 18586298)) (.spT (.lf 13913428 15809979) (.lf 16338705 18554371))) (.lf 26138103 29697382)) (.spT (.spC (.spT (.lf 13836083 15721177) (.lf 16322753 18526650)) (.spT (.lf 13822572 15700006) (.lf 16306813 18502739))) (.lf 26099833 29637406))) (.spC (.spT (.spC (.spT (.lf 13809109 15677499) (.lf 16290931 18477503)) (.spT (.lf 13788871 15657727) (.lf 16267055 18453628))) (.lf 26061675 29587932)) (.spT (.spC (.spT (.lf 13775419 15632850) (.lf 16251185 18426023)) (.spT (.lf 13755210 15605161) (.lf 16227345 18394236))) (.lf 26023518 29528132)))) (.spC (.spC (.spT (.spC (.spT (.lf 13741816 15588625) (.lf 16211544 18374984)) (.spT (.lf 13791635 15575489) (.lf 16195681 18359122))) (.lf 26013966 29537884)) (.spT (.spC (.spT (.lf 13776861 15551469) (.lf 16178332 18332120)) (.spT (.lf 13763400 15530475) (.lf 16162525 18308409))) (.lf 25988587 29460338))) (.spC (.spT (.spC (.spT (.lf 13741799 15497763) (.lf 16137158 18271337)) (.spT (.lf 13672090 15483373) (.lf 16129286 18255594))) (.lf 25950542 29441881)) (.spT (.spC (.spT (.lf 13714985 15459959) (.lf 16105671 18228121)) (.spT (.lf 13638747 15439080) (.lf 16089951 18204540))) (.lf 25953613 29382310)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13626189 15418587) (.lf 16075135 18181501)) (.spT (.lf 13612882 15397738) (.lf 16059437 18157954))) (.lf 25917054 29335676)) (.spT (.spC (.spT (.lf 13599594 15380910) (.lf 16043761 18138432)) (.spT (.lf 13523697 15297482) (.lf 16028086 18114919))) (.lf 25879108 29276276))) (.spC (.spT (.spC (.spT (.lf 13564921 15283020) (.lf 16002856 18096022)) (.spT (.lf 13495823 15253167) (.lf 15995050 18064797))) (.lf 25882162 29268134)) (.spT (.spC (.spT (.lf 13545060 15238837) (.lf 15979426 18047720)) (.spT (.lf 13531846 15218193) (.lf 15963836 18024336))) (.lf 25844267 29219064)))) (.spC (.spC (.spT (.spC (.spT (.lf 13516938 15191956) (.lf 15946249 17995007)) (.spT (.lf 13441547 15116928) (.lf 15930722 17979480))) (.lf 25847152 29200499)) (.spT (.spC (.spT (.lf 13428427 15099947) (.lf 15915172 17959705)) (.spT (.lf 13415338 15079467) (.lf 15899660 17936437))) (.lf 25821923 29154259))) (.spC (.spT (.spC (.spT (.lf 13395693 15058873) (.lf 15876377 17911659)) (.spT (.lf 13389159 15037031) (.lf 15868633 17888426))) (.lf 25784111 29105310)) (.spT (.spC (.spT (.lf 13369562 15021499) (.lf 15845407 17868721)) (.spT (.lf 13363034 14999679) (.lf 15837670 17845510))) (.lf 25758943 29059182))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13359314 14979075) (.lf 15833261 17824115)) (.spT (.lf 13333373 14969228) (.lf 15802517 17808742))) (.lf 25721165 29010248)) (.spT (.spC (.spT (.lf 13323899 14943172) (.lf 15791288 17780668)) (.spT (.lf 13317390 14929129) (.lf 15783573 17765240))) (.lf 25764526 28961501))) (.spC (.spT (.spC (.spT (.lf 13300863 14905374) (.lf 15763985 17737965)) (.spT (.lf 13287924 14885127) (.lf 15748651 17714963))) (.lf 25739390 28915556)) (.spT (.spC (.spT (.lf 13274947 14875883) (.lf 15733271 17702956)) (.spT (.lf 13262022 14855657) (.lf 15717951 17679976))) (.lf 25633391 28869631)))) (.spC (.spC (.spT (.spC (.spT (.lf 13246101 14842290) (.lf 15699083 17663219)) (.spT (.lf 13233128 14814300) (.lf 15683707 17632466))) (.lf 25676806 28902105)) (.spT (.spC (.spT (.lf 13229782 14801496) (.lf 15679742 17618950)) (.spT (.lf 13216888 14781319) (.lf 15664459 17596026))) (.lf 25651744 28866323))) (.spC (.spT (.spC (.spT (.lf 13203987 14772143) (.lf 15649170 17584103)) (.spT (.lf 13191105 14751985) (.lf 15633902 17561202))) (.lf 25626705 28820498)) (.spT (.spC (.spT (.lf 13178223 14730303) (.lf 15618635 17536777)) (.spT (.lf 13165360 14717797) (.lf 15603389 17521531))) (.lf 25589185 28771965)))))) = true) :=
  ⟨c4_B3_sub_77, c4_B3_sub_78⟩
