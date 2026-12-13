-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:46.175814+00:00
-- url     : https://prove2.me/submissions/c2ee0a44-d194-4444-af90-ba1e386e1206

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

theorem c4_B10_sub_99 :
    evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1409964335 1687907321) (.lf 1675085833 2025334683)) (.spT (.lf 1930907720 2338935227) (.lf 2162297488 2634156656))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_101_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16285834 18273987) (.lf 18907817 21228333)) (.spT (.lf 16269899 18258377) (.lf 18889316 21209833))) (.lf 29312629 32934185)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16269170 18227708) (.lf 18888469 21179031)) (.spT (.lf 16261226 18201480) (.lf 18879246 21151362))) (.lf 29298324 32860678)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16261998 18182569) (.lf 18880142 21132591)) (.spT (.lf 16246086 18185347) (.lf 18861669 21095644))) (.lf 29269726 32784362)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16245353 18157189) (.lf 18860818 21067354)) (.spT (.lf 16274241 18130982) (.lf 18851609 21039726))) (.lf 29255434 32722691)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p4 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16237456 18109573) (.lf 18851649 21018324)) (.spT (.lf 16229527 18083379) (.lf 18842445 20990709))) (.lf 29241212 32649585)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p5 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16236488 18062951) (.lf 18850525 20971528)) (.spT (.lf 16220678 18038251) (.lf 18832170 20943996))) (.lf 29320918 32588004)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p6 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16220632 18019265) (.lf 18832116 20925002)) (.spT (.lf 16257413 18019373) (.lf 18832116 20888328))) (.lf 29292284 32511796)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p7 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16204837 17963416) (.lf 18813779 20866324)) (.spT (.lf 16241583 17972656) (.lf 18813779 20838818))) (.lf 29292284 32453118)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p8 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16235314 17947985) (.lf 18806518 20813040)) (.spT (.lf 16227367 17921771) (.lf 18797312 20785424))) (.lf 29263651 32377288)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p9 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16225707 17900356) (.lf 18795389 20763716)) (.spT (.lf 16225707 17882037) (.lf 18795389 20745397))) (.lf 29263651 32224873)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p10 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16196855 17861438) (.lf 18804512 20726188)) (.spT (.lf 16217776 17836762) (.lf 18786202 20698723))) (.lf 29249348 32163433)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p11 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16217761 17808457) (.lf 18786184 20670415)) (.spT (.lf 16209861 17791550) (.lf 18777034 20652114))) (.lf 29235073 32102078)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p12 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16181084 17771143) (.lf 18786202 20633103)) (.spT (.lf 16201985 17737345) (.lf 18767910 20596519))) (.lf 29220868 32040919)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p13 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16136513 17716812) (.lf 18777034 20577376)) (.spT (.lf 16136513 17698529) (.lf 18777034 20559092))) (.lf 29206607 31979624)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p14 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16165290 17680738) (.lf 18767865 20539905)) (.spT (.lf 16165290 17662464) (.lf 18767865 20521631))) (.lf 29192346 31918312)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_101_p15 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16128634 17640535) (.lf 18767865 20499702)) (.spT (.lf 16186170 17680010) (.lf 18749591 20463153))) (.lf 29192346 31859834)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_101 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16285834 18273987) (.lf 18907817 21228333)) (.spT (.lf 16269899 18258377) (.lf 18889316 21209833))) (.lf 29312629 32934185)) (.spT (.spC (.spT (.lf 16269170 18227708) (.lf 18888469 21179031)) (.spT (.lf 16261226 18201480) (.lf 18879246 21151362))) (.lf 29298324 32860678))) (.spC (.spT (.spC (.spT (.lf 16261998 18182569) (.lf 18880142 21132591)) (.spT (.lf 16246086 18185347) (.lf 18861669 21095644))) (.lf 29269726 32784362)) (.spT (.spC (.spT (.lf 16245353 18157189) (.lf 18860818 21067354)) (.spT (.lf 16274241 18130982) (.lf 18851609 21039726))) (.lf 29255434 32722691)))) (.spC (.spC (.spT (.spC (.spT (.lf 16237456 18109573) (.lf 18851649 21018324)) (.spT (.lf 16229527 18083379) (.lf 18842445 20990709))) (.lf 29241212 32649585)) (.spT (.spC (.spT (.lf 16236488 18062951) (.lf 18850525 20971528)) (.spT (.lf 16220678 18038251) (.lf 18832170 20943996))) (.lf 29320918 32588004))) (.spC (.spT (.spC (.spT (.lf 16220632 18019265) (.lf 18832116 20925002)) (.spT (.lf 16257413 18019373) (.lf 18832116 20888328))) (.lf 29292284 32511796)) (.spT (.spC (.spT (.lf 16204837 17963416) (.lf 18813779 20866324)) (.spT (.lf 16241583 17972656) (.lf 18813779 20838818))) (.lf 29292284 32453118))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16235314 17947985) (.lf 18806518 20813040)) (.spT (.lf 16227367 17921771) (.lf 18797312 20785424))) (.lf 29263651 32377288)) (.spT (.spC (.spT (.lf 16225707 17900356) (.lf 18795389 20763716)) (.spT (.lf 16225707 17882037) (.lf 18795389 20745397))) (.lf 29263651 32224873))) (.spC (.spT (.spC (.spT (.lf 16196855 17861438) (.lf 18804512 20726188)) (.spT (.lf 16217776 17836762) (.lf 18786202 20698723))) (.lf 29249348 32163433)) (.spT (.spC (.spT (.lf 16217761 17808457) (.lf 18786184 20670415)) (.spT (.lf 16209861 17791550) (.lf 18777034 20652114))) (.lf 29235073 32102078)))) (.spC (.spC (.spT (.spC (.spT (.lf 16181084 17771143) (.lf 18786202 20633103)) (.spT (.lf 16201985 17737345) (.lf 18767910 20596519))) (.lf 29220868 32040919)) (.spT (.spC (.spT (.lf 16136513 17716812) (.lf 18777034 20577376)) (.spT (.lf 16136513 17698529) (.lf 18777034 20559092))) (.lf 29206607 31979624))) (.spC (.spT (.spC (.spT (.lf 16165290 17680738) (.lf 18767865 20539905)) (.spT (.lf 16165290 17662464) (.lf 18767865 20521631))) (.lf 29192346 31918312)) (.spT (.spC (.spT (.lf 16128634 17640535) (.lf 18767865 20499702)) (.spT (.lf 16186170 17680010) (.lf 18749591 20463153))) (.lf 29192346 31859834)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p0 c4_B10_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p2 c4_B10_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p4 c4_B10_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p6 c4_B10_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p8 c4_B10_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p10 c4_B10_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p12 c4_B10_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B10_sub_101_p14 c4_B10_sub_101_p15))))

private theorem c4_B10_sub_102_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16114640 17589775) (.lf 18751581 20446461)) (.spT (.lf 16122528 17570020) (.lf 18760760 20428104))) (.lf 29178168 31799067)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16179965 17617626) (.lf 18742403 20399701)) (.spT (.lf 16179965 17599269) (.lf 18742403 20381344))) (.lf 29084648 31658787)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16187904 17578916) (.lf 18751599 20362357)) (.spT (.lf 16179984 17561930) (.lf 18742425 20344009))) (.lf 29070447 31597597)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16179236 17540099) (.lf 18741558 20322049)) (.spT (.lf 16179236 17521788) (.lf 18741558 20303738))) (.lf 29084648 31553577)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p4 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16179228 17502643) (.lf 18741549 20284592)) (.spT (.lf 16179228 17484341) (.lf 18741549 20266290))) (.lf 29070433 31492328)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p5 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171328 17457264) (.lf 18732398 20237855)) (.spT (.lf 16171328 17438962) (.lf 18732398 20219552))) (.lf 29070433 31445591)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p6 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171332 17419908) (.lf 18732402 20200499)) (.spT (.lf 16171332 17401615) (.lf 18732402 20182206))) (.lf 29102959 31384472)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p7 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171332 17383322) (.lf 18732402 20163913)) (.spT (.lf 16171332 17365028) (.lf 18732402 20145619))) (.lf 29102959 31337758)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p8 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171363 17346205) (.lf 18732438 20126802)) (.spT (.lf 16171363 17327912) (.lf 18732438 20108508))) (.lf 29103015 31244807)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p9 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171363 17308638) (.lf 18732438 20089234)) (.spT (.lf 16171363 17290344) (.lf 18732438 20070941))) (.lf 29056300 31151379)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p10 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16164195 17264045) (.lf 18724135 20043409)) (.spT (.lf 16164195 17245706) (.lf 18724135 20025070))) (.lf 29056300 31104664)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p11 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16164195 17235670) (.lf 18724135 20015034)) (.spT (.lf 16164195 17217331) (.lf 18724135 19996695))) (.lf 29056300 31057950)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p12 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16091054 17188956) (.lf 18724135 19968320)) (.spT (.lf 16091054 17170617) (.lf 18724135 19949981))) (.lf 29056300 31011236)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p13 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16091054 17160580) (.lf 18724135 19939944)) (.spT (.lf 16091054 17142241) (.lf 18724135 19921605))) (.lf 29056300 30964521)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p14 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16105089 17129690) (.lf 18740467 19911478)) (.spT (.lf 16105089 17111442) (.lf 18740467 19893230))) (.lf 29149729 30917807)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_102_p15 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16106814 17094447) (.lf 18742474 19876533)) (.spT (.lf 16098934 17077469) (.lf 18733305 19858194))) (.lf 29056300 30882771)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_102 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16114640 17589775) (.lf 18751581 20446461)) (.spT (.lf 16122528 17570020) (.lf 18760760 20428104))) (.lf 29178168 31799067)) (.spT (.spC (.spT (.lf 16179965 17617626) (.lf 18742403 20399701)) (.spT (.lf 16179965 17599269) (.lf 18742403 20381344))) (.lf 29084648 31658787))) (.spC (.spT (.spC (.spT (.lf 16187904 17578916) (.lf 18751599 20362357)) (.spT (.lf 16179984 17561930) (.lf 18742425 20344009))) (.lf 29070447 31597597)) (.spT (.spC (.spT (.lf 16179236 17540099) (.lf 18741558 20322049)) (.spT (.lf 16179236 17521788) (.lf 18741558 20303738))) (.lf 29084648 31553577)))) (.spC (.spC (.spT (.spC (.spT (.lf 16179228 17502643) (.lf 18741549 20284592)) (.spT (.lf 16179228 17484341) (.lf 18741549 20266290))) (.lf 29070433 31492328)) (.spT (.spC (.spT (.lf 16171328 17457264) (.lf 18732398 20237855)) (.spT (.lf 16171328 17438962) (.lf 18732398 20219552))) (.lf 29070433 31445591))) (.spC (.spT (.spC (.spT (.lf 16171332 17419908) (.lf 18732402 20200499)) (.spT (.lf 16171332 17401615) (.lf 18732402 20182206))) (.lf 29102959 31384472)) (.spT (.spC (.spT (.lf 16171332 17383322) (.lf 18732402 20163913)) (.spT (.lf 16171332 17365028) (.lf 18732402 20145619))) (.lf 29102959 31337758))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16171363 17346205) (.lf 18732438 20126802)) (.spT (.lf 16171363 17327912) (.lf 18732438 20108508))) (.lf 29103015 31244807)) (.spT (.spC (.spT (.lf 16171363 17308638) (.lf 18732438 20089234)) (.spT (.lf 16171363 17290344) (.lf 18732438 20070941))) (.lf 29056300 31151379))) (.spC (.spT (.spC (.spT (.lf 16164195 17264045) (.lf 18724135 20043409)) (.spT (.lf 16164195 17245706) (.lf 18724135 20025070))) (.lf 29056300 31104664)) (.spT (.spC (.spT (.lf 16164195 17235670) (.lf 18724135 20015034)) (.spT (.lf 16164195 17217331) (.lf 18724135 19996695))) (.lf 29056300 31057950)))) (.spC (.spC (.spT (.spC (.spT (.lf 16091054 17188956) (.lf 18724135 19968320)) (.spT (.lf 16091054 17170617) (.lf 18724135 19949981))) (.lf 29056300 31011236)) (.spT (.spC (.spT (.lf 16091054 17160580) (.lf 18724135 19939944)) (.spT (.lf 16091054 17142241) (.lf 18724135 19921605))) (.lf 29056300 30964521))) (.spC (.spT (.spC (.spT (.lf 16105089 17129690) (.lf 18740467 19911478)) (.spT (.lf 16105089 17111442) (.lf 18740467 19893230))) (.lf 29149729 30917807)) (.spT (.spC (.spT (.lf 16106814 17094447) (.lf 18742474 19876533)) (.spT (.lf 16098934 17077469) (.lf 18733305 19858194))) (.lf 29056300 30882771)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p0 c4_B10_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p2 c4_B10_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p4 c4_B10_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p6 c4_B10_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p8 c4_B10_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p10 c4_B10_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p12 c4_B10_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B10_sub_102_p14 c4_B10_sub_102_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1409964335 1687907321) (.lf 1675085833 2025334683)) (.spT (.lf 1930907720 2338935227) (.lf 2162297488 2634156656))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16285834 18273987) (.lf 18907817 21228333)) (.spT (.lf 16269899 18258377) (.lf 18889316 21209833))) (.lf 29312629 32934185)) (.spT (.spC (.spT (.lf 16269170 18227708) (.lf 18888469 21179031)) (.spT (.lf 16261226 18201480) (.lf 18879246 21151362))) (.lf 29298324 32860678))) (.spC (.spT (.spC (.spT (.lf 16261998 18182569) (.lf 18880142 21132591)) (.spT (.lf 16246086 18185347) (.lf 18861669 21095644))) (.lf 29269726 32784362)) (.spT (.spC (.spT (.lf 16245353 18157189) (.lf 18860818 21067354)) (.spT (.lf 16274241 18130982) (.lf 18851609 21039726))) (.lf 29255434 32722691)))) (.spC (.spC (.spT (.spC (.spT (.lf 16237456 18109573) (.lf 18851649 21018324)) (.spT (.lf 16229527 18083379) (.lf 18842445 20990709))) (.lf 29241212 32649585)) (.spT (.spC (.spT (.lf 16236488 18062951) (.lf 18850525 20971528)) (.spT (.lf 16220678 18038251) (.lf 18832170 20943996))) (.lf 29320918 32588004))) (.spC (.spT (.spC (.spT (.lf 16220632 18019265) (.lf 18832116 20925002)) (.spT (.lf 16257413 18019373) (.lf 18832116 20888328))) (.lf 29292284 32511796)) (.spT (.spC (.spT (.lf 16204837 17963416) (.lf 18813779 20866324)) (.spT (.lf 16241583 17972656) (.lf 18813779 20838818))) (.lf 29292284 32453118))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16235314 17947985) (.lf 18806518 20813040)) (.spT (.lf 16227367 17921771) (.lf 18797312 20785424))) (.lf 29263651 32377288)) (.spT (.spC (.spT (.lf 16225707 17900356) (.lf 18795389 20763716)) (.spT (.lf 16225707 17882037) (.lf 18795389 20745397))) (.lf 29263651 32224873))) (.spC (.spT (.spC (.spT (.lf 16196855 17861438) (.lf 18804512 20726188)) (.spT (.lf 16217776 17836762) (.lf 18786202 20698723))) (.lf 29249348 32163433)) (.spT (.spC (.spT (.lf 16217761 17808457) (.lf 18786184 20670415)) (.spT (.lf 16209861 17791550) (.lf 18777034 20652114))) (.lf 29235073 32102078)))) (.spC (.spC (.spT (.spC (.spT (.lf 16181084 17771143) (.lf 18786202 20633103)) (.spT (.lf 16201985 17737345) (.lf 18767910 20596519))) (.lf 29220868 32040919)) (.spT (.spC (.spT (.lf 16136513 17716812) (.lf 18777034 20577376)) (.spT (.lf 16136513 17698529) (.lf 18777034 20559092))) (.lf 29206607 31979624))) (.spC (.spT (.spC (.spT (.lf 16165290 17680738) (.lf 18767865 20539905)) (.spT (.lf 16165290 17662464) (.lf 18767865 20521631))) (.lf 29192346 31918312)) (.spT (.spC (.spT (.lf 16128634 17640535) (.lf 18767865 20499702)) (.spT (.lf 16186170 17680010) (.lf 18749591 20463153))) (.lf 29192346 31859834)))))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16114640 17589775) (.lf 18751581 20446461)) (.spT (.lf 16122528 17570020) (.lf 18760760 20428104))) (.lf 29178168 31799067)) (.spT (.spC (.spT (.lf 16179965 17617626) (.lf 18742403 20399701)) (.spT (.lf 16179965 17599269) (.lf 18742403 20381344))) (.lf 29084648 31658787))) (.spC (.spT (.spC (.spT (.lf 16187904 17578916) (.lf 18751599 20362357)) (.spT (.lf 16179984 17561930) (.lf 18742425 20344009))) (.lf 29070447 31597597)) (.spT (.spC (.spT (.lf 16179236 17540099) (.lf 18741558 20322049)) (.spT (.lf 16179236 17521788) (.lf 18741558 20303738))) (.lf 29084648 31553577)))) (.spC (.spC (.spT (.spC (.spT (.lf 16179228 17502643) (.lf 18741549 20284592)) (.spT (.lf 16179228 17484341) (.lf 18741549 20266290))) (.lf 29070433 31492328)) (.spT (.spC (.spT (.lf 16171328 17457264) (.lf 18732398 20237855)) (.spT (.lf 16171328 17438962) (.lf 18732398 20219552))) (.lf 29070433 31445591))) (.spC (.spT (.spC (.spT (.lf 16171332 17419908) (.lf 18732402 20200499)) (.spT (.lf 16171332 17401615) (.lf 18732402 20182206))) (.lf 29102959 31384472)) (.spT (.spC (.spT (.lf 16171332 17383322) (.lf 18732402 20163913)) (.spT (.lf 16171332 17365028) (.lf 18732402 20145619))) (.lf 29102959 31337758))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16171363 17346205) (.lf 18732438 20126802)) (.spT (.lf 16171363 17327912) (.lf 18732438 20108508))) (.lf 29103015 31244807)) (.spT (.spC (.spT (.lf 16171363 17308638) (.lf 18732438 20089234)) (.spT (.lf 16171363 17290344) (.lf 18732438 20070941))) (.lf 29056300 31151379))) (.spC (.spT (.spC (.spT (.lf 16164195 17264045) (.lf 18724135 20043409)) (.spT (.lf 16164195 17245706) (.lf 18724135 20025070))) (.lf 29056300 31104664)) (.spT (.spC (.spT (.lf 16164195 17235670) (.lf 18724135 20015034)) (.spT (.lf 16164195 17217331) (.lf 18724135 19996695))) (.lf 29056300 31057950)))) (.spC (.spC (.spT (.spC (.spT (.lf 16091054 17188956) (.lf 18724135 19968320)) (.spT (.lf 16091054 17170617) (.lf 18724135 19949981))) (.lf 29056300 31011236)) (.spT (.spC (.spT (.lf 16091054 17160580) (.lf 18724135 19939944)) (.spT (.lf 16091054 17142241) (.lf 18724135 19921605))) (.lf 29056300 30964521))) (.spC (.spT (.spC (.spT (.lf 16105089 17129690) (.lf 18740467 19911478)) (.spT (.lf 16105089 17111442) (.lf 18740467 19893230))) (.lf 29149729 30917807)) (.spT (.spC (.spT (.lf 16106814 17094447) (.lf 18742474 19876533)) (.spT (.lf 16098934 17077469) (.lf 18733305 19858194))) (.lf 29056300 30882771)))))) = true) :=
  ⟨c4_B10_sub_99, c4_B10_bot_s2_1, c4_B10_sub_101, c4_B10_sub_102⟩
