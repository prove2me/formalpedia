-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:27.557815+00:00
-- url     : https://prove2.me/submissions/808945eb-4b6c-4ed3-acaa-b89cf42a67ed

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

private theorem c4_B10_sub_107_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65848366 73925882) (.lf 76276840 85695160)) (.spT (.lf 65784061 73639274) (.lf 76202351 85248225))) (.spC (.spT (.lf 65719944 73204743) (.lf 76128080 84802380)) (.spT (.lf 65623768 72813223) (.lf 76016673 84393888)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65591709 72410821) (.lf 75979537 83985829)) (.spT (.lf 65527717 72051482) (.lf 75905410 83615197))) (.spC (.spT (.lf 65463788 71988927) (.lf 75831356 83245144)) (.spT (.lf 65399859 71629649) (.lf 75757302 82874873)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65368081 71301161) (.lf 75720492 82540921)) (.spT (.lf 65368081 70968405) (.lf 75720492 82208165))) (.spC (.spT (.lf 65336178 70641369) (.lf 75683537 81875644)) (.spT (.lf 65336178 70308775) (.lf 75683537 81543050)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65304276 70018387) (.lf 75646582 81247177)) (.spT (.lf 65304276 69981450) (.lf 75646582 80914745))) (.spC (.spT (.lf 65336163 69717626) (.lf 75683519 80656260)) (.spT (.lf 65336163 69421988) (.lf 75683519 80360621)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p4 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65334748 69135600) (.lf 75681880 80073997)) (.spT (.lf 65398552 68866240) (.lf 75755788 79815319))) (.spC (.spT (.lf 65398598 68607211) (.lf 75755843 79556297)) (.spT (.lf 65430547 68379813) (.lf 75792851 79334248)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p5 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65494413 68147088) (.lf 75866831 79112216)) (.spT (.lf 65526392 68178923) (.lf 75903875 78852906))) (.spC (.spT (.lf 65590414 67946011) (.lf 75978037 78630423)) (.spT (.lf 65686541 67744769) (.lf 76089387 78444839)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p6 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65717569 67517114) (.lf 76125329 78222238)) (.spT (.lf 65813929 67315382) (.lf 76236950 78036204))) (.spC (.spT (.lf 65910289 67262624) (.lf 76348570 77850024)) (.spT (.lf 65974718 67065695) (.lf 76423202 77663443)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_107_p7 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66071802 66899738) (.lf 76535662 77513082)) (.spT (.lf 66168635 66697237) (.lf 76647830 77326136))) (.spC (.spT (.lf 66265751 66606676) (.lf 76760327 77176213)) (.spT (.lf 66362867 66516261) (.lf 76872824 77026217)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_107 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65848366 73925882) (.lf 76276840 85695160)) (.spT (.lf 65784061 73639274) (.lf 76202351 85248225))) (.spC (.spT (.lf 65719944 73204743) (.lf 76128080 84802380)) (.spT (.lf 65623768 72813223) (.lf 76016673 84393888)))) (.spC (.spC (.spT (.lf 65591709 72410821) (.lf 75979537 83985829)) (.spT (.lf 65527717 72051482) (.lf 75905410 83615197))) (.spC (.spT (.lf 65463788 71988927) (.lf 75831356 83245144)) (.spT (.lf 65399859 71629649) (.lf 75757302 82874873))))) (.spC (.spC (.spC (.spT (.lf 65368081 71301161) (.lf 75720492 82540921)) (.spT (.lf 65368081 70968405) (.lf 75720492 82208165))) (.spC (.spT (.lf 65336178 70641369) (.lf 75683537 81875644)) (.spT (.lf 65336178 70308775) (.lf 75683537 81543050)))) (.spC (.spC (.spT (.lf 65304276 70018387) (.lf 75646582 81247177)) (.spT (.lf 65304276 69981450) (.lf 75646582 80914745))) (.spC (.spT (.lf 65336163 69717626) (.lf 75683519 80656260)) (.spT (.lf 65336163 69421988) (.lf 75683519 80360621)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65334748 69135600) (.lf 75681880 80073997)) (.spT (.lf 65398552 68866240) (.lf 75755788 79815319))) (.spC (.spT (.lf 65398598 68607211) (.lf 75755843 79556297)) (.spT (.lf 65430547 68379813) (.lf 75792851 79334248)))) (.spC (.spC (.spT (.lf 65494413 68147088) (.lf 75866831 79112216)) (.spT (.lf 65526392 68178923) (.lf 75903875 78852906))) (.spC (.spT (.lf 65590414 67946011) (.lf 75978037 78630423)) (.spT (.lf 65686541 67744769) (.lf 76089387 78444839))))) (.spC (.spC (.spC (.spT (.lf 65717569 67517114) (.lf 76125329 78222238)) (.spT (.lf 65813929 67315382) (.lf 76236950 78036204))) (.spC (.spT (.lf 65910289 67262624) (.lf 76348570 77850024)) (.spT (.lf 65974718 67065695) (.lf 76423202 77663443)))) (.spC (.spC (.spT (.lf 66071802 66899738) (.lf 76535662 77513082)) (.spT (.lf 66168635 66697237) (.lf 76647830 77326136))) (.spC (.spT (.lf 66265751 66606676) (.lf 76760327 77176213)) (.spT (.lf 66362867 66516261) (.lf 76872824 77026217))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B10_sub_107_p0 c4_B10_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B10_sub_107_p2 c4_B10_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B10_sub_107_p4 c4_B10_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B10_sub_107_p6 c4_B10_sub_107_p7)))

private theorem c4_B10_sub_108_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117874852 131628768) (.lf 138421845 155420023)) (.spT (.lf 117644628 130592759) (.lf 138151490 153797892))) (.spC (.spT (.lf 117415301 129827981) (.lf 137882188 152449278)) (.spT (.lf 117300638 128503567) (.lf 137747538 151102772)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_108_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117130037 127197689) (.lf 137547200 149764027)) (.spT (.lf 117130037 126526072) (.lf 137547200 148555116))) (.spC (.spT (.lf 116535841 125395926) (.lf 137480071 147414219)) (.spT (.lf 117072873 124321863) (.lf 137480071 146340156)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_108_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117185974 123635127) (.lf 137612887 145405916)) (.spT (.lf 116974288 122683783) (.lf 137680081 144465203))) (.spC (.spT (.lf 117145888 122045376) (.lf 137882057 143589448)) (.spT (.lf 117374912 121464392) (.lf 138151621 142780755)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_108_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117872611 120887260) (.lf 138419213 141974562)) (.spT (.lf 117947473 120215882) (.lf 138825531 141365084))) (.spC (.spT (.lf 118293248 119543078) (.lf 139232513 140754281)) (.spT (.lf 118640149 119141151) (.lf 139640819 140141822)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_108 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 117874852 131628768) (.lf 138421845 155420023)) (.spT (.lf 117644628 130592759) (.lf 138151490 153797892))) (.spC (.spT (.lf 117415301 129827981) (.lf 137882188 152449278)) (.spT (.lf 117300638 128503567) (.lf 137747538 151102772)))) (.spC (.spC (.spT (.lf 117130037 127197689) (.lf 137547200 149764027)) (.spT (.lf 117130037 126526072) (.lf 137547200 148555116))) (.spC (.spT (.lf 116535841 125395926) (.lf 137480071 147414219)) (.spT (.lf 117072873 124321863) (.lf 137480071 146340156))))) (.spC (.spC (.spC (.spT (.lf 117185974 123635127) (.lf 137612887 145405916)) (.spT (.lf 116974288 122683783) (.lf 137680081 144465203))) (.spC (.spT (.lf 117145888 122045376) (.lf 137882057 143589448)) (.spT (.lf 117374912 121464392) (.lf 138151621 142780755)))) (.spC (.spC (.spT (.lf 117872611 120887260) (.lf 138419213 141974562)) (.spT (.lf 117947473 120215882) (.lf 138825531 141365084))) (.spC (.spT (.lf 118293248 119543078) (.lf 139232513 140754281)) (.spT (.lf 118640149 119141151) (.lf 139640819 140141822)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B10_sub_108_p0 c4_B10_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B10_sub_108_p2 c4_B10_sub_108_p3))

private theorem c4_B10_sub_109_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 220640918 246176791) (.lf 220640918 246176791)) (.lf 302359776 339131992)) (.spT (.spC (.lf 219780719 242787768) (.lf 219780719 242787768)) (.lf 301180985 332328061))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_109_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 219566508 237998741) (.lf 219566508 237998741)) (.lf 300887437 327451763)) (.spT (.spC (.lf 219566508 234699293) (.lf 219566508 234699293)) (.lf 300887437 321102780))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_109_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 219883851 231866823) (.lf 219883851 231866823)) (.lf 301322315 317377210)) (.spT (.spC (.lf 220421202 228833529) (.lf 220421202 228833529)) (.lf 302058684 313532417))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_109_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 221496904 226457404) (.lf 303532794 310544191)) (.spT (.lf 222581609 224196094) (.lf 305534478 307406580))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_109 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 220640918 246176791) (.lf 220640918 246176791)) (.lf 302359776 339131992)) (.spT (.spC (.lf 219780719 242787768) (.lf 219780719 242787768)) (.lf 301180985 332328061))) (.spC (.spT (.spC (.lf 219566508 237998741) (.lf 219566508 237998741)) (.lf 300887437 327451763)) (.spT (.spC (.lf 219566508 234699293) (.lf 219566508 234699293)) (.lf 300887437 321102780)))) (.spC (.spC (.spT (.spC (.lf 219883851 231866823) (.lf 219883851 231866823)) (.lf 301322315 317377210)) (.spT (.spC (.lf 220421202 228833529) (.lf 220421202 228833529)) (.lf 302058684 313532417))) (.spC (.spT (.lf 221496904 226457404) (.lf 303532794 310544191)) (.spT (.lf 222581609 224196094) (.lf 305534478 307406580))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B10_sub_109_p0 c4_B10_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B10_sub_109_p2 c4_B10_sub_109_p3))

private theorem c4_B10_sub_110_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383356500 430389669) (.lf 423927706 475928778)) (.spT (.lf 382686689 422301898) (.lf 422274967 466838711))) (.lf 579805535 650354018)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_110_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382032409 415186979) (.lf 421553003 458824301)) (.spT (.lf 381209063 408614658) (.lf 421553003 451428635))) (.lf 579239319 627743622)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_110_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382299114 403289147) (.lf 421847298 445309093)) (.spT (.lf 383801272 398151379) (.lf 423504852 440336433))) (.lf 581494231 609498949)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_110_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 384561330 393632167) (.lf 425260045 435161468)) (.spT (.lf 387195312 390439043) (.lf 428172785 431416517))) (.lf 586620037 596422756)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_110 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 383356500 430389669) (.lf 423927706 475928778)) (.spT (.lf 382686689 422301898) (.lf 422274967 466838711))) (.lf 579805535 650354018)) (.spT (.spC (.spT (.lf 382032409 415186979) (.lf 421553003 458824301)) (.spT (.lf 381209063 408614658) (.lf 421553003 451428635))) (.lf 579239319 627743622))) (.spC (.spT (.spC (.spT (.lf 382299114 403289147) (.lf 421847298 445309093)) (.spT (.lf 383801272 398151379) (.lf 423504852 440336433))) (.lf 581494231 609498949)) (.spT (.spC (.spT (.lf 384561330 393632167) (.lf 425260045 435161468)) (.spT (.lf 387195312 390439043) (.lf 428172785 431416517))) (.lf 586620037 596422756)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B10_sub_110_p0 c4_B10_sub_110_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B10_sub_110_p2 c4_B10_sub_110_p3))

private theorem c4_B10_sub_111_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 737195996 826673569) (.lf 813457651 912467930)) (.spT (.lf 735758967 796712748) (.lf 811871964 880754182))) (.spC (.lf 1108806617 1229546687) (.lf 1108806617 1229546687))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_111_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 738604904 775467418) (.lf 815012308 856650285)) (.spT (.lf 745860355 758670424) (.lf 823018322 837435849))) (.lf 1121553719 1160463721)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_111 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 737195996 826673569) (.lf 813457651 912467930)) (.spT (.lf 735758967 796712748) (.lf 811871964 880754182))) (.spC (.lf 1108806617 1229546687) (.lf 1108806617 1229546687))) (.spT (.spC (.spT (.lf 738604904 775467418) (.lf 815012308 856650285)) (.spT (.lf 745860355 758670424) (.lf 823018322 837435849))) (.lf 1121553719 1160463721))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B10_sub_111_p0 c4_B10_sub_111_p1)

private theorem c4_B10_sub_112_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1391266820 1547653412) (.lf 1659966421 1852179626)) (.spT (.lf 1409033489 1458661700) (.lf 1684188097 1745911016))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_112_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1911925016 2140234220) (.lf 2150418780 2414502049)) (.spT (.lf 1943934620 2016459073) (.spC (.lf 2190206711 2274842907) (.lf 2190206711 2274842907)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_112 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1391266820 1547653412) (.lf 1659966421 1852179626)) (.spT (.lf 1409033489 1458661700) (.lf 1684188097 1745911016))) (.spC (.spT (.lf 1911925016 2140234220) (.lf 2150418780 2414502049)) (.spT (.lf 1943934620 2016459073) (.spC (.lf 2190206711 2274842907) (.lf 2190206711 2274842907))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B10_sub_112_p0 c4_B10_sub_112_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65848366 73925882) (.lf 76276840 85695160)) (.spT (.lf 65784061 73639274) (.lf 76202351 85248225))) (.spC (.spT (.lf 65719944 73204743) (.lf 76128080 84802380)) (.spT (.lf 65623768 72813223) (.lf 76016673 84393888)))) (.spC (.spC (.spT (.lf 65591709 72410821) (.lf 75979537 83985829)) (.spT (.lf 65527717 72051482) (.lf 75905410 83615197))) (.spC (.spT (.lf 65463788 71988927) (.lf 75831356 83245144)) (.spT (.lf 65399859 71629649) (.lf 75757302 82874873))))) (.spC (.spC (.spC (.spT (.lf 65368081 71301161) (.lf 75720492 82540921)) (.spT (.lf 65368081 70968405) (.lf 75720492 82208165))) (.spC (.spT (.lf 65336178 70641369) (.lf 75683537 81875644)) (.spT (.lf 65336178 70308775) (.lf 75683537 81543050)))) (.spC (.spC (.spT (.lf 65304276 70018387) (.lf 75646582 81247177)) (.spT (.lf 65304276 69981450) (.lf 75646582 80914745))) (.spC (.spT (.lf 65336163 69717626) (.lf 75683519 80656260)) (.spT (.lf 65336163 69421988) (.lf 75683519 80360621)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65334748 69135600) (.lf 75681880 80073997)) (.spT (.lf 65398552 68866240) (.lf 75755788 79815319))) (.spC (.spT (.lf 65398598 68607211) (.lf 75755843 79556297)) (.spT (.lf 65430547 68379813) (.lf 75792851 79334248)))) (.spC (.spC (.spT (.lf 65494413 68147088) (.lf 75866831 79112216)) (.spT (.lf 65526392 68178923) (.lf 75903875 78852906))) (.spC (.spT (.lf 65590414 67946011) (.lf 75978037 78630423)) (.spT (.lf 65686541 67744769) (.lf 76089387 78444839))))) (.spC (.spC (.spC (.spT (.lf 65717569 67517114) (.lf 76125329 78222238)) (.spT (.lf 65813929 67315382) (.lf 76236950 78036204))) (.spC (.spT (.lf 65910289 67262624) (.lf 76348570 77850024)) (.spT (.lf 65974718 67065695) (.lf 76423202 77663443)))) (.spC (.spC (.spT (.lf 66071802 66899738) (.lf 76535662 77513082)) (.spT (.lf 66168635 66697237) (.lf 76647830 77326136))) (.spC (.spT (.lf 66265751 66606676) (.lf 76760327 77176213)) (.spT (.lf 66362867 66516261) (.lf 76872824 77026217))))))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 117874852 131628768) (.lf 138421845 155420023)) (.spT (.lf 117644628 130592759) (.lf 138151490 153797892))) (.spC (.spT (.lf 117415301 129827981) (.lf 137882188 152449278)) (.spT (.lf 117300638 128503567) (.lf 137747538 151102772)))) (.spC (.spC (.spT (.lf 117130037 127197689) (.lf 137547200 149764027)) (.spT (.lf 117130037 126526072) (.lf 137547200 148555116))) (.spC (.spT (.lf 116535841 125395926) (.lf 137480071 147414219)) (.spT (.lf 117072873 124321863) (.lf 137480071 146340156))))) (.spC (.spC (.spC (.spT (.lf 117185974 123635127) (.lf 137612887 145405916)) (.spT (.lf 116974288 122683783) (.lf 137680081 144465203))) (.spC (.spT (.lf 117145888 122045376) (.lf 137882057 143589448)) (.spT (.lf 117374912 121464392) (.lf 138151621 142780755)))) (.spC (.spC (.spT (.lf 117872611 120887260) (.lf 138419213 141974562)) (.spT (.lf 117947473 120215882) (.lf 138825531 141365084))) (.spC (.spT (.lf 118293248 119543078) (.lf 139232513 140754281)) (.spT (.lf 118640149 119141151) (.lf 139640819 140141822)))))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 220640918 246176791) (.lf 220640918 246176791)) (.lf 302359776 339131992)) (.spT (.spC (.lf 219780719 242787768) (.lf 219780719 242787768)) (.lf 301180985 332328061))) (.spC (.spT (.spC (.lf 219566508 237998741) (.lf 219566508 237998741)) (.lf 300887437 327451763)) (.spT (.spC (.lf 219566508 234699293) (.lf 219566508 234699293)) (.lf 300887437 321102780)))) (.spC (.spC (.spT (.spC (.lf 219883851 231866823) (.lf 219883851 231866823)) (.lf 301322315 317377210)) (.spT (.spC (.lf 220421202 228833529) (.lf 220421202 228833529)) (.lf 302058684 313532417))) (.spC (.spT (.lf 221496904 226457404) (.lf 303532794 310544191)) (.spT (.lf 222581609 224196094) (.lf 305534478 307406580))))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 383356500 430389669) (.lf 423927706 475928778)) (.spT (.lf 382686689 422301898) (.lf 422274967 466838711))) (.lf 579805535 650354018)) (.spT (.spC (.spT (.lf 382032409 415186979) (.lf 421553003 458824301)) (.spT (.lf 381209063 408614658) (.lf 421553003 451428635))) (.lf 579239319 627743622))) (.spC (.spT (.spC (.spT (.lf 382299114 403289147) (.lf 421847298 445309093)) (.spT (.lf 383801272 398151379) (.lf 423504852 440336433))) (.lf 581494231 609498949)) (.spT (.spC (.spT (.lf 384561330 393632167) (.lf 425260045 435161468)) (.spT (.lf 387195312 390439043) (.lf 428172785 431416517))) (.lf 586620037 596422756)))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 737195996 826673569) (.lf 813457651 912467930)) (.spT (.lf 735758967 796712748) (.lf 811871964 880754182))) (.spC (.lf 1108806617 1229546687) (.lf 1108806617 1229546687))) (.spT (.spC (.spT (.lf 738604904 775467418) (.lf 815012308 856650285)) (.spT (.lf 745860355 758670424) (.lf 823018322 837435849))) (.lf 1121553719 1160463721))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1391266820 1547653412) (.lf 1659966421 1852179626)) (.spT (.lf 1409033489 1458661700) (.lf 1684188097 1745911016))) (.spC (.spT (.lf 1911925016 2140234220) (.lf 2150418780 2414502049)) (.spT (.lf 1943934620 2016459073) (.spC (.lf 2190206711 2274842907) (.lf 2190206711 2274842907))))) = true) :=
  ⟨c4_B10_sub_107, c4_B10_sub_108, c4_B10_sub_109, c4_B10_sub_110, c4_B10_sub_111, c4_B10_sub_112⟩
