-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:23:27.172004+00:00
-- url     : https://prove2.me/submissions/1b872c9a-359f-4331-9509-89dcfbed1795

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

theorem c4_B11_sub_31 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 261023982 579014397) (.lf 309361757 692608167)) (.spT (.lf 269113112 581758022) (.lf 320432356 696913400))) (.spC (.spT (.lf 277831413 585071180) (.lf 330813218 701372702)) (.spT (.lf 286092010 589520376) (.lf 340649091 706618502)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_32 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 511486612 1161029882) (.lf 606206355 1393093253)) (.spT (.lf 545585719 1175869309) (.lf 646620112 1413300131))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_33 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1009749987 2347588792) (.lf 1009749987 2347588792)) (.lf 1174981803 2806566059)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_35_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14024609 27352880) (.lf 17599509 34502681)) (.spT (.lf 13956263 27130421) (.lf 17513742 34245378))) (.spC (.spT (.lf 13874977 26916771) (.lf 17411736 33990288)) (.spT (.lf 13807360 26696685) (.lf 17326883 33735731)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_35_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13483202 26352158) (.lf 17258499 33498255)) (.spT (.lf 13417559 26017507) (.lf 17174475 33262989))) (.spC (.spT (.lf 13352374 25819104) (.lf 17091039 33029386)) (.spT (.lf 13300318 25630661) (.lf 17024407 32812833)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_35_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13236595 25451948) (.lf 16942841 32599709)) (.spT (.lf 13184990 25281652) (.lf 16876787 32401547))) (.spC (.spT (.lf 13120823 25102767) (.lf 16794653 32188011)) (.spT (.lf 13069669 24933961) (.lf 16729177 31991582)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_35_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12758338 24505682) (.lf 16663951 31796161)) (.spT (.lf 12708598 24339205) (.lf 16598985 31601261))) (.spC (.spT (.lf 12671462 24198736) (.lf 16550481 31439571)) (.spT (.lf 12622061 24033392) (.lf 16485957 31245998)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_35 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 14024609 27352880) (.lf 17599509 34502681)) (.spT (.lf 13956263 27130421) (.lf 17513742 34245378))) (.spC (.spT (.lf 13874977 26916771) (.lf 17411736 33990288)) (.spT (.lf 13807360 26696685) (.lf 17326883 33735731)))) (.spC (.spC (.spT (.lf 13483202 26352158) (.lf 17258499 33498255)) (.spT (.lf 13417559 26017507) (.lf 17174475 33262989))) (.spC (.spT (.lf 13352374 25819104) (.lf 17091039 33029386)) (.spT (.lf 13300318 25630661) (.lf 17024407 32812833))))) (.spC (.spC (.spC (.spT (.lf 13236595 25451948) (.lf 16942841 32599709)) (.spT (.lf 13184990 25281652) (.lf 16876787 32401547))) (.spC (.spT (.lf 13120823 25102767) (.lf 16794653 32188011)) (.spT (.lf 13069669 24933961) (.lf 16729177 31991582)))) (.spC (.spC (.spT (.lf 12758338 24505682) (.lf 16663951 31796161)) (.spT (.lf 12708598 24339205) (.lf 16598985 31601261))) (.spC (.spT (.lf 12671462 24198736) (.lf 16550481 31439571)) (.spT (.lf 12622061 24033392) (.lf 16485957 31245998)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B11_sub_35_p0 c4_B11_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B11_sub_35_p2 c4_B11_sub_35_p3))

private theorem c4_B11_sub_36_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 12576779 23895930) (.lf 16426813 31082661)) (.spT (.spC (.lf 12539969 23628744) (.lf 12539969 23628744)) (.lf 16378734 30922399))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12503492 23475197) (.lf 12503492 23475197)) (.lf 16331092 30747636)) (.spT (.spC (.lf 12454745 23344377) (.lf 12381768 23271400)) (.lf 16267423 30588464))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 12418173 23095753) (.spT (.lf 10395976 19450037) (.lf 12321156 23107880))) (.lf 16219655 30445284)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10375830 19388044) (.lf 12297280 23038799)) (.spT (.lf 10335061 19305750) (.lf 12248961 22942160))) (.lf 16156420 30287198)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p4 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10314836 19241261) (.lf 12224990 22870555)) (.spT (.lf 10294491 19176082) (.lf 12200878 22798218))) (.lf 16124803 30152994)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p5 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10174989 19009862) (.lf 12171949 22718503)) (.spT (.lf 10155096 18945723) (.lf 12148153 22647113))) (.lf 16077654 30003690)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p6 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10125413 18872758) (.lf 12112644 22563329)) (.spT (.lf 10105579 18808807) (.lf 12088917 22492148))) (.lf 16030660 29862813)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p7 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10075963 18749636) (.lf 12053488 22422183)) (.spT (.lf 10056167 18685809) (.lf 12029808 22351141))) (.lf 15999380 29737695)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p8 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10035726 18621423) (.lf 12005354 22279305)) (.spT (.lf 10011308 18560219) (.lf 11976144 22209200))) (.lf 15952614 29597410)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p9 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9991745 18497458) (.lf 11952742 22139309)) (.spT (.lf 9972268 18440483) (.lf 11929442 22075235))) (.lf 15905923 29465120)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p10 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9948054 18378484) (.lf 11900476 22004410)) (.spT (.lf 9835833 18223046) (.lf 11877233 21934681))) (.lf 15867301 29341488)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p11 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9818056 18166477) (.lf 11855765 21871404)) (.spT (.lf 9798954 18116021) (.lf 11832700 21813740))) (.lf 15828619 29217706)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p12 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9775031 18055634) (.lf 11803811 21744325)) (.spT (.lf 9755976 17999549) (.lf 11780802 21681049))) (.lf 15789975 29094105)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_36_p13 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9742725 17937853) (.lf 11764799 21614353)) (.spT (.lf 9704889 17883598) (.lf 11719111 21545820))) (.lf 15759180 28978625)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_36 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 12576779 23895930) (.lf 16426813 31082661)) (.spT (.spC (.lf 12539969 23628744) (.lf 12539969 23628744)) (.lf 16378734 30922399))) (.spC (.spT (.spC (.lf 12503492 23475197) (.lf 12503492 23475197)) (.lf 16331092 30747636)) (.spT (.spC (.lf 12454745 23344377) (.lf 12381768 23271400)) (.lf 16267423 30588464)))) (.spC (.spC (.spT (.spC (.lf 12418173 23095753) (.spT (.lf 10395976 19450037) (.lf 12321156 23107880))) (.lf 16219655 30445284)) (.spT (.spC (.spT (.lf 10375830 19388044) (.lf 12297280 23038799)) (.spT (.lf 10335061 19305750) (.lf 12248961 22942160))) (.lf 16156420 30287198))) (.spC (.spT (.spC (.spT (.lf 10314836 19241261) (.lf 12224990 22870555)) (.spT (.lf 10294491 19176082) (.lf 12200878 22798218))) (.lf 16124803 30152994)) (.spT (.spC (.spT (.lf 10174989 19009862) (.lf 12171949 22718503)) (.spT (.lf 10155096 18945723) (.lf 12148153 22647113))) (.lf 16077654 30003690))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10125413 18872758) (.lf 12112644 22563329)) (.spT (.lf 10105579 18808807) (.lf 12088917 22492148))) (.lf 16030660 29862813)) (.spT (.spC (.spT (.lf 10075963 18749636) (.lf 12053488 22422183)) (.spT (.lf 10056167 18685809) (.lf 12029808 22351141))) (.lf 15999380 29737695))) (.spC (.spT (.spC (.spT (.lf 10035726 18621423) (.lf 12005354 22279305)) (.spT (.lf 10011308 18560219) (.lf 11976144 22209200))) (.lf 15952614 29597410)) (.spT (.spC (.spT (.lf 9991745 18497458) (.lf 11952742 22139309)) (.spT (.lf 9972268 18440483) (.lf 11929442 22075235))) (.lf 15905923 29465120)))) (.spC (.spC (.spT (.spC (.spT (.lf 9948054 18378484) (.lf 11900476 22004410)) (.spT (.lf 9835833 18223046) (.lf 11877233 21934681))) (.lf 15867301 29341488)) (.spT (.spC (.spT (.lf 9818056 18166477) (.lf 11855765 21871404)) (.spT (.lf 9798954 18116021) (.lf 11832700 21813740))) (.lf 15828619 29217706))) (.spC (.spT (.spC (.spT (.lf 9775031 18055634) (.lf 11803811 21744325)) (.spT (.lf 9755976 17999549) (.lf 11780802 21681049))) (.lf 15789975 29094105)) (.spT (.spC (.spT (.lf 9742725 17937853) (.lf 11764799 21614353)) (.spT (.lf 9704889 17883598) (.lf 11719111 21545820))) (.lf 15759180 28978625)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p0 c4_B11_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p2 c4_B11_sub_36_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p4 c4_B11_sub_36_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p6 c4_B11_sub_36_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p8 c4_B11_sub_36_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p10 c4_B11_sub_36_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B11_sub_36_p12 c4_B11_sub_36_p13))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 261023982 579014397) (.lf 309361757 692608167)) (.spT (.lf 269113112 581758022) (.lf 320432356 696913400))) (.spC (.spT (.lf 277831413 585071180) (.lf 330813218 701372702)) (.spT (.lf 286092010 589520376) (.lf 340649091 706618502)))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 511486612 1161029882) (.lf 606206355 1393093253)) (.spT (.lf 545585719 1175869309) (.lf 646620112 1413300131))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1009749987 2347588792) (.lf 1009749987 2347588792)) (.lf 1174981803 2806566059)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 14024609 27352880) (.lf 17599509 34502681)) (.spT (.lf 13956263 27130421) (.lf 17513742 34245378))) (.spC (.spT (.lf 13874977 26916771) (.lf 17411736 33990288)) (.spT (.lf 13807360 26696685) (.lf 17326883 33735731)))) (.spC (.spC (.spT (.lf 13483202 26352158) (.lf 17258499 33498255)) (.spT (.lf 13417559 26017507) (.lf 17174475 33262989))) (.spC (.spT (.lf 13352374 25819104) (.lf 17091039 33029386)) (.spT (.lf 13300318 25630661) (.lf 17024407 32812833))))) (.spC (.spC (.spC (.spT (.lf 13236595 25451948) (.lf 16942841 32599709)) (.spT (.lf 13184990 25281652) (.lf 16876787 32401547))) (.spC (.spT (.lf 13120823 25102767) (.lf 16794653 32188011)) (.spT (.lf 13069669 24933961) (.lf 16729177 31991582)))) (.spC (.spC (.spT (.lf 12758338 24505682) (.lf 16663951 31796161)) (.spT (.lf 12708598 24339205) (.lf 16598985 31601261))) (.spC (.spT (.lf 12671462 24198736) (.lf 16550481 31439571)) (.spT (.lf 12622061 24033392) (.lf 16485957 31245998)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 12576779 23895930) (.lf 16426813 31082661)) (.spT (.spC (.lf 12539969 23628744) (.lf 12539969 23628744)) (.lf 16378734 30922399))) (.spC (.spT (.spC (.lf 12503492 23475197) (.lf 12503492 23475197)) (.lf 16331092 30747636)) (.spT (.spC (.lf 12454745 23344377) (.lf 12381768 23271400)) (.lf 16267423 30588464)))) (.spC (.spC (.spT (.spC (.lf 12418173 23095753) (.spT (.lf 10395976 19450037) (.lf 12321156 23107880))) (.lf 16219655 30445284)) (.spT (.spC (.spT (.lf 10375830 19388044) (.lf 12297280 23038799)) (.spT (.lf 10335061 19305750) (.lf 12248961 22942160))) (.lf 16156420 30287198))) (.spC (.spT (.spC (.spT (.lf 10314836 19241261) (.lf 12224990 22870555)) (.spT (.lf 10294491 19176082) (.lf 12200878 22798218))) (.lf 16124803 30152994)) (.spT (.spC (.spT (.lf 10174989 19009862) (.lf 12171949 22718503)) (.spT (.lf 10155096 18945723) (.lf 12148153 22647113))) (.lf 16077654 30003690))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10125413 18872758) (.lf 12112644 22563329)) (.spT (.lf 10105579 18808807) (.lf 12088917 22492148))) (.lf 16030660 29862813)) (.spT (.spC (.spT (.lf 10075963 18749636) (.lf 12053488 22422183)) (.spT (.lf 10056167 18685809) (.lf 12029808 22351141))) (.lf 15999380 29737695))) (.spC (.spT (.spC (.spT (.lf 10035726 18621423) (.lf 12005354 22279305)) (.spT (.lf 10011308 18560219) (.lf 11976144 22209200))) (.lf 15952614 29597410)) (.spT (.spC (.spT (.lf 9991745 18497458) (.lf 11952742 22139309)) (.spT (.lf 9972268 18440483) (.lf 11929442 22075235))) (.lf 15905923 29465120)))) (.spC (.spC (.spT (.spC (.spT (.lf 9948054 18378484) (.lf 11900476 22004410)) (.spT (.lf 9835833 18223046) (.lf 11877233 21934681))) (.lf 15867301 29341488)) (.spT (.spC (.spT (.lf 9818056 18166477) (.lf 11855765 21871404)) (.spT (.lf 9798954 18116021) (.lf 11832700 21813740))) (.lf 15828619 29217706))) (.spC (.spT (.spC (.spT (.lf 9775031 18055634) (.lf 11803811 21744325)) (.spT (.lf 9755976 17999549) (.lf 11780802 21681049))) (.lf 15789975 29094105)) (.spT (.spC (.spT (.lf 9742725 17937853) (.lf 11764799 21614353)) (.spT (.lf 9704889 17883598) (.lf 11719111 21545820))) (.lf 15759180 28978625)))))) = true) :=
  ⟨c4_B11_sub_31, c4_B11_sub_32, c4_B11_sub_33, c4_B11_bot_s0_4, c4_B11_sub_35, c4_B11_sub_36⟩
