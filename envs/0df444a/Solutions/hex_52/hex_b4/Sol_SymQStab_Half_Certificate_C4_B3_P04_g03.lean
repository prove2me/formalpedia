-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:15.563885+00:00
-- url     : https://prove2.me/submissions/b583d8ba-f18c-4bef-8285-c36bbdcc3008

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

private theorem c4_B3_sub_98_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17795241 17795241) (.lf 19421247 21200005)) (.spT (.lf 17767564 17767564) (.lf 19402262 21162036))) (.lf 30079164 32845877)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17740166 17740166) (.lf 19381248 21138219)) (.spT (.lf 17713045 17713045) (.lf 19352940 21100475))) (.lf 32026753 32026753)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p2 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17686199 17686199) (.lf 19334050 21076782)) (.spT (.lf 17659624 17659624) (.lf 19315197 21048502))) (.lf 32004080 32004080)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p3 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17633317 17633317) (.lf 19305770 21021983)) (.spT (.lf 17607277 17607277) (.lf 19286926 20993717))) (.lf 31982768 31982768)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p4 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17581500 17581500) (.lf 19268133 20970143)) (.spT (.lf 17555985 17555985) (.lf 19249307 20941905))) (.lf 31962794 31962794)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p5 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17530728 17530728) (.lf 19230518 20911544)) (.spT (.lf 17505726 17505726) (.lf 19221114 20883333))) (.lf 31944136 31944136)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p6 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17480978 17480978) (.lf 19199812 20857216)) (.spT (.lf 17456481 17456481) (.lf 19181117 20829174))) (.lf 31926771 31926771)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p7 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17432233 17432233) (.lf 19162408 20805340)) (.spT (.lf 17408231 17408231) (.lf 19153065 20786655))) (.lf 30095782 32690898)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p8 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17384474 17384474) (.lf 19140483 20753617)) (.spT (.lf 17360957 17360957) (.lf 19121900 20735034))) (.lf 30081173 32652175)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p9 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17337681 17337681) (.lf 19103280 20711206)) (.spT (.lf 17314641 17314641) (.lf 19093993 20683346))) (.lf 30162551 32613245)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p10 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17291837 17291837) (.lf 19075356 20653166)) (.spT (.lf 17269266 17269266) (.lf 19056800 20634611))) (.lf 30133110 32571422)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p11 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17246925 17246925) (.lf 19047495 20620094)) (.spT (.lf 17224814 17224814) (.lf 19028948 20583000))) (.lf 30118396 32532529)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p12 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17202929 17202929) (.lf 19019661 20565321)) (.spT (.lf 17181268 17181268) (.lf 19001124 20546783))) (.lf 30103697 32589535)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p13 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17159830 17159830) (.lf 18991850 20532307)) (.spT (.lf 17138613 17138613) (.lf 18982586 20504514))) (.lf 30089005 32550653)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p14 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17117615 17117615) (.lf 18964048 20480765)) (.spT (.lf 17096834 17096834) (.lf 18954789 20462245))) (.lf 30074299 32511756)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_98_p15 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17076267 17076267) (.lf 18936283 20431993)) (.spT (.lf 17055914 17055914) (.lf 18927027 20413482))) (.lf 30059621 32484879)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_98 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17795241 17795241) (.lf 19421247 21200005)) (.spT (.lf 17767564 17767564) (.lf 19402262 21162036))) (.lf 30079164 32845877)) (.spT (.spC (.spT (.lf 17740166 17740166) (.lf 19381248 21138219)) (.spT (.lf 17713045 17713045) (.lf 19352940 21100475))) (.lf 32026753 32026753))) (.spC (.spT (.spC (.spT (.lf 17686199 17686199) (.lf 19334050 21076782)) (.spT (.lf 17659624 17659624) (.lf 19315197 21048502))) (.lf 32004080 32004080)) (.spT (.spC (.spT (.lf 17633317 17633317) (.lf 19305770 21021983)) (.spT (.lf 17607277 17607277) (.lf 19286926 20993717))) (.lf 31982768 31982768)))) (.spC (.spC (.spT (.spC (.spT (.lf 17581500 17581500) (.lf 19268133 20970143)) (.spT (.lf 17555985 17555985) (.lf 19249307 20941905))) (.lf 31962794 31962794)) (.spT (.spC (.spT (.lf 17530728 17530728) (.lf 19230518 20911544)) (.spT (.lf 17505726 17505726) (.lf 19221114 20883333))) (.lf 31944136 31944136))) (.spC (.spT (.spC (.spT (.lf 17480978 17480978) (.lf 19199812 20857216)) (.spT (.lf 17456481 17456481) (.lf 19181117 20829174))) (.lf 31926771 31926771)) (.spT (.spC (.spT (.lf 17432233 17432233) (.lf 19162408 20805340)) (.spT (.lf 17408231 17408231) (.lf 19153065 20786655))) (.lf 30095782 32690898))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17384474 17384474) (.lf 19140483 20753617)) (.spT (.lf 17360957 17360957) (.lf 19121900 20735034))) (.lf 30081173 32652175)) (.spT (.spC (.spT (.lf 17337681 17337681) (.lf 19103280 20711206)) (.spT (.lf 17314641 17314641) (.lf 19093993 20683346))) (.lf 30162551 32613245))) (.spC (.spT (.spC (.spT (.lf 17291837 17291837) (.lf 19075356 20653166)) (.spT (.lf 17269266 17269266) (.lf 19056800 20634611))) (.lf 30133110 32571422)) (.spT (.spC (.spT (.lf 17246925 17246925) (.lf 19047495 20620094)) (.spT (.lf 17224814 17224814) (.lf 19028948 20583000))) (.lf 30118396 32532529)))) (.spC (.spC (.spT (.spC (.spT (.lf 17202929 17202929) (.lf 19019661 20565321)) (.spT (.lf 17181268 17181268) (.lf 19001124 20546783))) (.lf 30103697 32589535)) (.spT (.spC (.spT (.lf 17159830 17159830) (.lf 18991850 20532307)) (.spT (.lf 17138613 17138613) (.lf 18982586 20504514))) (.lf 30089005 32550653))) (.spC (.spT (.spC (.spT (.lf 17117615 17117615) (.lf 18964048 20480765)) (.spT (.lf 17096834 17096834) (.lf 18954789 20462245))) (.lf 30074299 32511756)) (.spT (.spC (.spT (.lf 17076267 17076267) (.lf 18936283 20431993)) (.spT (.lf 17055914 17055914) (.lf 18927027 20413482))) (.lf 30059621 32484879)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p0 c4_B3_sub_98_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p2 c4_B3_sub_98_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p4 c4_B3_sub_98_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p6 c4_B3_sub_98_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p8 c4_B3_sub_98_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p10 c4_B3_sub_98_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p12 c4_B3_sub_98_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B3_sub_98_p14 c4_B3_sub_98_p15))))

private theorem c4_B3_sub_99_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17035772 17035772) (.lf 18917939 20399440)) (.spT (.lf 17015840 17015840) (.lf 18908688 20371687))) (.lf 30045187 32446538)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16996115 16996115) (.lf 18886822 20347859)) (.spT (.lf 16976596 16976596) (.lf 18886822 20329451))) (.lf 30140872 32422616)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p2 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16957281 16957281) (.lf 18868400 20314924)) (.spT (.lf 16938169 16938169) (.lf 18859201 20296525))) (.lf 30126155 32479424)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p3 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16919258 16919258) (.lf 18850001 20272615)) (.spT (.lf 16900546 16900546) (.lf 18840802 20254216))) (.lf 30126155 32455514)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p4 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16882031 16882031) (.lf 18822420 20238866)) (.spT (.lf 16863712 16863712) (.lf 18813225 20220476))) (.lf 30111466 32428661)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p5 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16845588 16845588) (.lf 18813225 20205773)) (.spT (.lf 16827656 16827656) (.lf 18794835 20187383))) (.lf 30111466 32404763)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p6 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16809916 16809916) (.lf 18785658 20166457)) (.spT (.lf 16792366 16792366) (.lf 18767277 20148076))) (.lf 30144536 32377872)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p7 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16775003 16775003) (.lf 18765480 20124189)) (.spT (.lf 16757828 16757828) (.lf 18756313 20105855))) (.lf 30144536 32353985)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p8 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16740837 16740837) (.lf 18745168 20091193)) (.spT (.lf 16724031 16724031) (.lf 18736024 20072905))) (.lf 30192316 32377908)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p9 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16707407 16707407) (.lf 18726880 20058909)) (.spT (.lf 16690964 16690964) (.lf 18717736 20040621))) (.lf 30192316 32365965)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p10 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16674700 16674700) (.lf 18708592 20025878)) (.spT (.lf 16658615 16658615) (.lf 18708592 20007590))) (.lf 30192316 32342079)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p11 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16642707 16642707) (.lf 18697348 19992848)) (.spT (.lf 16626974 16626974) (.lf 18688228 19974607))) (.lf 30240089 32318192)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p12 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16611416 16611416) (.lf 18685918 19969522)) (.spT (.lf 15750892 16806635) (.lf 18667724 19942230))) (.lf 30287861 32354022)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p13 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15743216 16793375) (.lf 18658626 19927441)) (.spT (.lf 15743216 16784277) (.lf 18658626 19918343))) (.lf 30287861 32330135)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p14 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15735540 16764765) (.lf 18649529 19897303)) (.spT (.lf 15727864 16830010) (.lf 18640432 19888205))) (.lf 30287861 32318192)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_99_p15 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15727864 16815030) (.lf 18640432 19873225)) (.spT (.lf 15720185 16798319) (.lf 18631330 19855022))) (.lf 30302650 32309282)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_99 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17035772 17035772) (.lf 18917939 20399440)) (.spT (.lf 17015840 17015840) (.lf 18908688 20371687))) (.lf 30045187 32446538)) (.spT (.spC (.spT (.lf 16996115 16996115) (.lf 18886822 20347859)) (.spT (.lf 16976596 16976596) (.lf 18886822 20329451))) (.lf 30140872 32422616))) (.spC (.spT (.spC (.spT (.lf 16957281 16957281) (.lf 18868400 20314924)) (.spT (.lf 16938169 16938169) (.lf 18859201 20296525))) (.lf 30126155 32479424)) (.spT (.spC (.spT (.lf 16919258 16919258) (.lf 18850001 20272615)) (.spT (.lf 16900546 16900546) (.lf 18840802 20254216))) (.lf 30126155 32455514)))) (.spC (.spC (.spT (.spC (.spT (.lf 16882031 16882031) (.lf 18822420 20238866)) (.spT (.lf 16863712 16863712) (.lf 18813225 20220476))) (.lf 30111466 32428661)) (.spT (.spC (.spT (.lf 16845588 16845588) (.lf 18813225 20205773)) (.spT (.lf 16827656 16827656) (.lf 18794835 20187383))) (.lf 30111466 32404763))) (.spC (.spT (.spC (.spT (.lf 16809916 16809916) (.lf 18785658 20166457)) (.spT (.lf 16792366 16792366) (.lf 18767277 20148076))) (.lf 30144536 32377872)) (.spT (.spC (.spT (.lf 16775003 16775003) (.lf 18765480 20124189)) (.spT (.lf 16757828 16757828) (.lf 18756313 20105855))) (.lf 30144536 32353985))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16740837 16740837) (.lf 18745168 20091193)) (.spT (.lf 16724031 16724031) (.lf 18736024 20072905))) (.lf 30192316 32377908)) (.spT (.spC (.spT (.lf 16707407 16707407) (.lf 18726880 20058909)) (.spT (.lf 16690964 16690964) (.lf 18717736 20040621))) (.lf 30192316 32365965))) (.spC (.spT (.spC (.spT (.lf 16674700 16674700) (.lf 18708592 20025878)) (.spT (.lf 16658615 16658615) (.lf 18708592 20007590))) (.lf 30192316 32342079)) (.spT (.spC (.spT (.lf 16642707 16642707) (.lf 18697348 19992848)) (.spT (.lf 16626974 16626974) (.lf 18688228 19974607))) (.lf 30240089 32318192)))) (.spC (.spC (.spT (.spC (.spT (.lf 16611416 16611416) (.lf 18685918 19969522)) (.spT (.lf 15750892 16806635) (.lf 18667724 19942230))) (.lf 30287861 32354022)) (.spT (.spC (.spT (.lf 15743216 16793375) (.lf 18658626 19927441)) (.spT (.lf 15743216 16784277) (.lf 18658626 19918343))) (.lf 30287861 32330135))) (.spC (.spT (.spC (.spT (.lf 15735540 16764765) (.lf 18649529 19897303)) (.spT (.lf 15727864 16830010) (.lf 18640432 19888205))) (.lf 30287861 32318192)) (.spT (.spC (.spT (.lf 15727864 16815030) (.lf 18640432 19873225)) (.spT (.lf 15720185 16798319) (.lf 18631330 19855022))) (.lf 30302650 32309282)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p0 c4_B3_sub_99_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p2 c4_B3_sub_99_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p4 c4_B3_sub_99_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p6 c4_B3_sub_99_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p8 c4_B3_sub_99_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p10 c4_B3_sub_99_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p12 c4_B3_sub_99_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B3_sub_99_p14 c4_B3_sub_99_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17795241 17795241) (.lf 19421247 21200005)) (.spT (.lf 17767564 17767564) (.lf 19402262 21162036))) (.lf 30079164 32845877)) (.spT (.spC (.spT (.lf 17740166 17740166) (.lf 19381248 21138219)) (.spT (.lf 17713045 17713045) (.lf 19352940 21100475))) (.lf 32026753 32026753))) (.spC (.spT (.spC (.spT (.lf 17686199 17686199) (.lf 19334050 21076782)) (.spT (.lf 17659624 17659624) (.lf 19315197 21048502))) (.lf 32004080 32004080)) (.spT (.spC (.spT (.lf 17633317 17633317) (.lf 19305770 21021983)) (.spT (.lf 17607277 17607277) (.lf 19286926 20993717))) (.lf 31982768 31982768)))) (.spC (.spC (.spT (.spC (.spT (.lf 17581500 17581500) (.lf 19268133 20970143)) (.spT (.lf 17555985 17555985) (.lf 19249307 20941905))) (.lf 31962794 31962794)) (.spT (.spC (.spT (.lf 17530728 17530728) (.lf 19230518 20911544)) (.spT (.lf 17505726 17505726) (.lf 19221114 20883333))) (.lf 31944136 31944136))) (.spC (.spT (.spC (.spT (.lf 17480978 17480978) (.lf 19199812 20857216)) (.spT (.lf 17456481 17456481) (.lf 19181117 20829174))) (.lf 31926771 31926771)) (.spT (.spC (.spT (.lf 17432233 17432233) (.lf 19162408 20805340)) (.spT (.lf 17408231 17408231) (.lf 19153065 20786655))) (.lf 30095782 32690898))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17384474 17384474) (.lf 19140483 20753617)) (.spT (.lf 17360957 17360957) (.lf 19121900 20735034))) (.lf 30081173 32652175)) (.spT (.spC (.spT (.lf 17337681 17337681) (.lf 19103280 20711206)) (.spT (.lf 17314641 17314641) (.lf 19093993 20683346))) (.lf 30162551 32613245))) (.spC (.spT (.spC (.spT (.lf 17291837 17291837) (.lf 19075356 20653166)) (.spT (.lf 17269266 17269266) (.lf 19056800 20634611))) (.lf 30133110 32571422)) (.spT (.spC (.spT (.lf 17246925 17246925) (.lf 19047495 20620094)) (.spT (.lf 17224814 17224814) (.lf 19028948 20583000))) (.lf 30118396 32532529)))) (.spC (.spC (.spT (.spC (.spT (.lf 17202929 17202929) (.lf 19019661 20565321)) (.spT (.lf 17181268 17181268) (.lf 19001124 20546783))) (.lf 30103697 32589535)) (.spT (.spC (.spT (.lf 17159830 17159830) (.lf 18991850 20532307)) (.spT (.lf 17138613 17138613) (.lf 18982586 20504514))) (.lf 30089005 32550653))) (.spC (.spT (.spC (.spT (.lf 17117615 17117615) (.lf 18964048 20480765)) (.spT (.lf 17096834 17096834) (.lf 18954789 20462245))) (.lf 30074299 32511756)) (.spT (.spC (.spT (.lf 17076267 17076267) (.lf 18936283 20431993)) (.spT (.lf 17055914 17055914) (.lf 18927027 20413482))) (.lf 30059621 32484879)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17035772 17035772) (.lf 18917939 20399440)) (.spT (.lf 17015840 17015840) (.lf 18908688 20371687))) (.lf 30045187 32446538)) (.spT (.spC (.spT (.lf 16996115 16996115) (.lf 18886822 20347859)) (.spT (.lf 16976596 16976596) (.lf 18886822 20329451))) (.lf 30140872 32422616))) (.spC (.spT (.spC (.spT (.lf 16957281 16957281) (.lf 18868400 20314924)) (.spT (.lf 16938169 16938169) (.lf 18859201 20296525))) (.lf 30126155 32479424)) (.spT (.spC (.spT (.lf 16919258 16919258) (.lf 18850001 20272615)) (.spT (.lf 16900546 16900546) (.lf 18840802 20254216))) (.lf 30126155 32455514)))) (.spC (.spC (.spT (.spC (.spT (.lf 16882031 16882031) (.lf 18822420 20238866)) (.spT (.lf 16863712 16863712) (.lf 18813225 20220476))) (.lf 30111466 32428661)) (.spT (.spC (.spT (.lf 16845588 16845588) (.lf 18813225 20205773)) (.spT (.lf 16827656 16827656) (.lf 18794835 20187383))) (.lf 30111466 32404763))) (.spC (.spT (.spC (.spT (.lf 16809916 16809916) (.lf 18785658 20166457)) (.spT (.lf 16792366 16792366) (.lf 18767277 20148076))) (.lf 30144536 32377872)) (.spT (.spC (.spT (.lf 16775003 16775003) (.lf 18765480 20124189)) (.spT (.lf 16757828 16757828) (.lf 18756313 20105855))) (.lf 30144536 32353985))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16740837 16740837) (.lf 18745168 20091193)) (.spT (.lf 16724031 16724031) (.lf 18736024 20072905))) (.lf 30192316 32377908)) (.spT (.spC (.spT (.lf 16707407 16707407) (.lf 18726880 20058909)) (.spT (.lf 16690964 16690964) (.lf 18717736 20040621))) (.lf 30192316 32365965))) (.spC (.spT (.spC (.spT (.lf 16674700 16674700) (.lf 18708592 20025878)) (.spT (.lf 16658615 16658615) (.lf 18708592 20007590))) (.lf 30192316 32342079)) (.spT (.spC (.spT (.lf 16642707 16642707) (.lf 18697348 19992848)) (.spT (.lf 16626974 16626974) (.lf 18688228 19974607))) (.lf 30240089 32318192)))) (.spC (.spC (.spT (.spC (.spT (.lf 16611416 16611416) (.lf 18685918 19969522)) (.spT (.lf 15750892 16806635) (.lf 18667724 19942230))) (.lf 30287861 32354022)) (.spT (.spC (.spT (.lf 15743216 16793375) (.lf 18658626 19927441)) (.spT (.lf 15743216 16784277) (.lf 18658626 19918343))) (.lf 30287861 32330135))) (.spC (.spT (.spC (.spT (.lf 15735540 16764765) (.lf 18649529 19897303)) (.spT (.lf 15727864 16830010) (.lf 18640432 19888205))) (.lf 30287861 32318192)) (.spT (.spC (.spT (.lf 15727864 16815030) (.lf 18640432 19873225)) (.spT (.lf 15720185 16798319) (.lf 18631330 19855022))) (.lf 30302650 32309282)))))) = true) :=
  ⟨c4_B3_sub_98, c4_B3_sub_99⟩
