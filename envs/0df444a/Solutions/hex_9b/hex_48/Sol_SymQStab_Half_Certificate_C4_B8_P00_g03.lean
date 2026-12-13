-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:28.023811+00:00
-- url     : https://prove2.me/submissions/1488f654-91d7-4c44-85f4-f9f3076079a3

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_17_p0 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 48723185 97146854) (.lf 48723185 97146854)) (.spC (.lf 48344016 95345803) (.lf 48344016 95345803))) (.spC (.spC (.lf 48109932 93844298) (.lf 48109932 93844298)) (.spC (.lf 48015967 92810686) (.lf 48015967 92810686)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_17_p1 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 48016333 91950247) (.lf 48016333 91950247)) (.spC (.lf 48063224 91270328) (.lf 48063224 91270328))) (.spC (.spC (.lf 48157189 90706260) (.lf 48157189 90706260)) (.spC (.lf 48298413 90282590) (.lf 48298413 90282590)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_17 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 48723185 97146854) (.lf 48723185 97146854)) (.spC (.lf 48344016 95345803) (.lf 48344016 95345803))) (.spC (.spC (.lf 48109932 93844298) (.lf 48109932 93844298)) (.spC (.lf 48015967 92810686) (.lf 48015967 92810686)))) (.spC (.spC (.spC (.lf 48016333 91950247) (.lf 48016333 91950247)) (.spC (.lf 48063224 91270328) (.lf 48063224 91270328))) (.spC (.spC (.lf 48157189 90706260) (.lf 48157189 90706260)) (.spC (.lf 48298413 90282590) (.lf 48298413 90282590))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B8_sub_17_p0 c4_B8_sub_17_p1)

private theorem c4_B8_sub_18_p0 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 86988474 174664238) (.lf 86988474 174664238)) (.spC (.lf 87243822 173132151) (.lf 87243822 173132151))) (.spC (.spC (.lf 87583703 172026892) (.lf 87583703 172026892)) (.spC (.lf 88012195 171169909) (.lf 88012195 171169909)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_18_p1 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 88529487 170558325) (.lf 88529487 170558325)) (.spC (.lf 89049739 170211491) (.lf 89049739 170211491))) (.spC (.spC (.lf 89660021 169949406) (.lf 89660021 169949406)) (.spC (.lf 90186916 169773774) (.lf 90186916 169773774)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_18 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 86988474 174664238) (.lf 86988474 174664238)) (.spC (.lf 87243822 173132151) (.lf 87243822 173132151))) (.spC (.spC (.lf 87583703 172026892) (.lf 87583703 172026892)) (.spC (.lf 88012195 171169909) (.lf 88012195 171169909)))) (.spC (.spC (.spC (.lf 88529487 170558325) (.lf 88529487 170558325)) (.spC (.lf 89049739 170211491) (.lf 89049739 170211491))) (.spC (.spC (.lf 89660021 169949406) (.lf 89660021 169949406)) (.spC (.lf 90186916 169773774) (.lf 90186916 169773774))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B8_sub_18_p0 c4_B8_sub_18_p1)

theorem c4_B8_sub_19 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 163771827 331152399) (.lf 163771827 331152399)) (.spC (.lf 166512103 329701665) (.lf 166512103 329701665))) (.spC (.spC (.lf 169465488 329523167) (.lf 169465488 329523167)) (.spC (.lf 172470787 330191011) (.lf 172470787 330191011)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_20 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 263907914 543932764) (.lf 314234540 651950887)) (.spT (.lf 271155249 544301128) (.lf 321369184 652261089))) (.spC (.spT (.lf 275241364 544055474) (.lf 327729252 654152020)) (.spT (.lf 280941629 546974414) (.lf 334516544 656737655)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_21 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 515314934 1090544278) (.lf 610743626 1314801703)) (.spT (.lf 537988791 1099190117) (.lf 637616345 1323352114))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_22 :
    evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1000066218 2224039513) (.lf 1000066218 2224039513)) (.lf 1174389687 2673610565)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B8_sub_24_p0 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14613954 27129505) (.lf 18161030 33656125)) (.spT (.lf 14521506 26747007) (.lf 18046143 33373325))) (.spC (.spT (.lf 14422484 26511022) (.lf 17923087 33092156)) (.spT (.lf 14199018 26287693) (.lf 17818376 32830378)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p1 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14102706 26003640) (.lf 17697514 32571076)) (.spT (.lf 14020314 25732030) (.lf 17594120 32329825))) (.spC (.spT (.lf 13938403 25530630) (.lf 17491329 32089878)) (.spT (.lf 13734557 25188138) (.lf 17406171 31851438)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p2 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13777867 25001666) (.lf 17289873 31620445)) (.spT (.lf 13576370 24815031) (.lf 17205696 31401586))) (.spC (.spT (.lf 13363291 24501802) (.lf 17105012 31183448)) (.spT (.lf 13444304 24327793) (.lf 17038326 30983389)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p3 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13233693 24151696) (.lf 16939127 30768542)) (.spT (.lf 13169201 23870641) (.lf 16856578 30586934))) (.spC (.spT (.lf 13092362 23712961) (.lf 16758224 30390066)) (.spT (.lf 13041320 23542990) (.lf 16692890 30194063)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p4 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12981234 23389365) (.lf 16615980 30009795)) (.spT (.lf 12788793 23114305) (.lf 16535005 29831651))) (.spC (.spT (.lf 12739055 22979518) (.lf 16470698 29670739)) (.spT (.lf 12677034 22819643) (.lf 16390509 29478287)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p5 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12627608 22701941) (.lf 16326604 29334624)) (.spT (.lf 12451323 22560714) (.lf 16262953 29167539))) (.spC (.spT (.lf 12402780 22166950) (.lf 16199549 29001135)) (.spT (.lf 12354426 22193348) (.lf 16136393 28874823)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p6 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 12306459 21937204) (.lf 16073743 28718314)) (.spT (.lf 12258481 21822643) (.lf 16011077 28577316))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p7 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12210666 21692662) (.lf 12210666 21692662)) (.lf 15948625 28420988)) (.spT (.spC (.lf 12100958 21516826) (.lf 12100958 21516826)) (.lf 15886386 28280951))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p8 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12003835 21343236) (.lf 12003835 21343236)) (.lf 15840113 28149534)) (.spT (.spC (.lf 11962887 21227506) (.spT (.lf 10056767 17871341) (.lf 11974569 21239189))) (.lf 15786077 28010586))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p9 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10032188 17814417) (.lf 11945303 21174033)) (.spT (.lf 10007743 17706200) (.lf 11916196 21104178))) (.lf 15732147 27887370)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_24_p10 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9983348 17647898) (.lf 11887149 21037593)) (.spT (.lf 9958987 17592353) (.lf 11858142 20973777))) (.lf 15678480 27757035)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_24 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14613954 27129505) (.lf 18161030 33656125)) (.spT (.lf 14521506 26747007) (.lf 18046143 33373325))) (.spC (.spT (.lf 14422484 26511022) (.lf 17923087 33092156)) (.spT (.lf 14199018 26287693) (.lf 17818376 32830378)))) (.spC (.spC (.spT (.lf 14102706 26003640) (.lf 17697514 32571076)) (.spT (.lf 14020314 25732030) (.lf 17594120 32329825))) (.spC (.spT (.lf 13938403 25530630) (.lf 17491329 32089878)) (.spT (.lf 13734557 25188138) (.lf 17406171 31851438))))) (.spC (.spC (.spC (.spT (.lf 13777867 25001666) (.lf 17289873 31620445)) (.spT (.lf 13576370 24815031) (.lf 17205696 31401586))) (.spC (.spT (.lf 13363291 24501802) (.lf 17105012 31183448)) (.spT (.lf 13444304 24327793) (.lf 17038326 30983389)))) (.spC (.spC (.spT (.lf 13233693 24151696) (.lf 16939127 30768542)) (.spT (.lf 13169201 23870641) (.lf 16856578 30586934))) (.spC (.spT (.lf 13092362 23712961) (.lf 16758224 30390066)) (.spT (.lf 13041320 23542990) (.lf 16692890 30194063)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12981234 23389365) (.lf 16615980 30009795)) (.spT (.lf 12788793 23114305) (.lf 16535005 29831651))) (.spC (.spT (.lf 12739055 22979518) (.lf 16470698 29670739)) (.spT (.lf 12677034 22819643) (.lf 16390509 29478287)))) (.spC (.spC (.spT (.lf 12627608 22701941) (.lf 16326604 29334624)) (.spT (.lf 12451323 22560714) (.lf 16262953 29167539))) (.spC (.spT (.lf 12402780 22166950) (.lf 16199549 29001135)) (.spT (.lf 12354426 22193348) (.lf 16136393 28874823))))) (.spC (.spC (.spC (.spT (.lf 12306459 21937204) (.lf 16073743 28718314)) (.spT (.lf 12258481 21822643) (.lf 16011077 28577316))) (.spC (.spT (.spC (.lf 12210666 21692662) (.lf 12210666 21692662)) (.lf 15948625 28420988)) (.spT (.spC (.lf 12100958 21516826) (.lf 12100958 21516826)) (.lf 15886386 28280951)))) (.spC (.spC (.spT (.spC (.lf 12003835 21343236) (.lf 12003835 21343236)) (.lf 15840113 28149534)) (.spT (.spC (.lf 11962887 21227506) (.spT (.lf 10056767 17871341) (.lf 11974569 21239189))) (.lf 15786077 28010586))) (.spC (.spT (.spC (.spT (.lf 10032188 17814417) (.lf 11945303 21174033)) (.spT (.lf 10007743 17706200) (.lf 11916196 21104178))) (.lf 15732147 27887370)) (.spT (.spC (.spT (.lf 9983348 17647898) (.lf 11887149 21037593)) (.spT (.lf 9958987 17592353) (.lf 11858142 20973777))) (.lf 15678480 27757035))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B8_sub_24_p0 c4_B8_sub_24_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B8_sub_24_p2 c4_B8_sub_24_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B8_sub_24_p4 c4_B8_sub_24_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) c4_B8_sub_24_p6 c4_B8_sub_24_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) c4_B8_sub_24_p8 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B8_sub_24_p9 c4_B8_sub_24_p10)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 48723185 97146854) (.lf 48723185 97146854)) (.spC (.lf 48344016 95345803) (.lf 48344016 95345803))) (.spC (.spC (.lf 48109932 93844298) (.lf 48109932 93844298)) (.spC (.lf 48015967 92810686) (.lf 48015967 92810686)))) (.spC (.spC (.spC (.lf 48016333 91950247) (.lf 48016333 91950247)) (.spC (.lf 48063224 91270328) (.lf 48063224 91270328))) (.spC (.spC (.lf 48157189 90706260) (.lf 48157189 90706260)) (.spC (.lf 48298413 90282590) (.lf 48298413 90282590))))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 86988474 174664238) (.lf 86988474 174664238)) (.spC (.lf 87243822 173132151) (.lf 87243822 173132151))) (.spC (.spC (.lf 87583703 172026892) (.lf 87583703 172026892)) (.spC (.lf 88012195 171169909) (.lf 88012195 171169909)))) (.spC (.spC (.spC (.lf 88529487 170558325) (.lf 88529487 170558325)) (.spC (.lf 89049739 170211491) (.lf 89049739 170211491))) (.spC (.spC (.lf 89660021 169949406) (.lf 89660021 169949406)) (.spC (.lf 90186916 169773774) (.lf 90186916 169773774))))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 163771827 331152399) (.lf 163771827 331152399)) (.spC (.lf 166512103 329701665) (.lf 166512103 329701665))) (.spC (.spC (.lf 169465488 329523167) (.lf 169465488 329523167)) (.spC (.lf 172470787 330191011) (.lf 172470787 330191011)))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 263907914 543932764) (.lf 314234540 651950887)) (.spT (.lf 271155249 544301128) (.lf 321369184 652261089))) (.spC (.spT (.lf 275241364 544055474) (.lf 327729252 654152020)) (.spT (.lf 280941629 546974414) (.lf 334516544 656737655)))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 515314934 1090544278) (.lf 610743626 1314801703)) (.spT (.lf 537988791 1099190117) (.lf 637616345 1323352114))) = true) ∧
    (evalC4Tree fn4_B8_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1000066218 2224039513) (.lf 1000066218 2224039513)) (.lf 1174389687 2673610565)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 14613954 27129505) (.lf 18161030 33656125)) (.spT (.lf 14521506 26747007) (.lf 18046143 33373325))) (.spC (.spT (.lf 14422484 26511022) (.lf 17923087 33092156)) (.spT (.lf 14199018 26287693) (.lf 17818376 32830378)))) (.spC (.spC (.spT (.lf 14102706 26003640) (.lf 17697514 32571076)) (.spT (.lf 14020314 25732030) (.lf 17594120 32329825))) (.spC (.spT (.lf 13938403 25530630) (.lf 17491329 32089878)) (.spT (.lf 13734557 25188138) (.lf 17406171 31851438))))) (.spC (.spC (.spC (.spT (.lf 13777867 25001666) (.lf 17289873 31620445)) (.spT (.lf 13576370 24815031) (.lf 17205696 31401586))) (.spC (.spT (.lf 13363291 24501802) (.lf 17105012 31183448)) (.spT (.lf 13444304 24327793) (.lf 17038326 30983389)))) (.spC (.spC (.spT (.lf 13233693 24151696) (.lf 16939127 30768542)) (.spT (.lf 13169201 23870641) (.lf 16856578 30586934))) (.spC (.spT (.lf 13092362 23712961) (.lf 16758224 30390066)) (.spT (.lf 13041320 23542990) (.lf 16692890 30194063)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12981234 23389365) (.lf 16615980 30009795)) (.spT (.lf 12788793 23114305) (.lf 16535005 29831651))) (.spC (.spT (.lf 12739055 22979518) (.lf 16470698 29670739)) (.spT (.lf 12677034 22819643) (.lf 16390509 29478287)))) (.spC (.spC (.spT (.lf 12627608 22701941) (.lf 16326604 29334624)) (.spT (.lf 12451323 22560714) (.lf 16262953 29167539))) (.spC (.spT (.lf 12402780 22166950) (.lf 16199549 29001135)) (.spT (.lf 12354426 22193348) (.lf 16136393 28874823))))) (.spC (.spC (.spC (.spT (.lf 12306459 21937204) (.lf 16073743 28718314)) (.spT (.lf 12258481 21822643) (.lf 16011077 28577316))) (.spC (.spT (.spC (.lf 12210666 21692662) (.lf 12210666 21692662)) (.lf 15948625 28420988)) (.spT (.spC (.lf 12100958 21516826) (.lf 12100958 21516826)) (.lf 15886386 28280951)))) (.spC (.spC (.spT (.spC (.lf 12003835 21343236) (.lf 12003835 21343236)) (.lf 15840113 28149534)) (.spT (.spC (.lf 11962887 21227506) (.spT (.lf 10056767 17871341) (.lf 11974569 21239189))) (.lf 15786077 28010586))) (.spC (.spT (.spC (.spT (.lf 10032188 17814417) (.lf 11945303 21174033)) (.spT (.lf 10007743 17706200) (.lf 11916196 21104178))) (.lf 15732147 27887370)) (.spT (.spC (.spT (.lf 9983348 17647898) (.lf 11887149 21037593)) (.spT (.lf 9958987 17592353) (.lf 11858142 20973777))) (.lf 15678480 27757035))))))) = true) :=
  ⟨c4_B8_sub_17, c4_B8_sub_18, c4_B8_sub_19, c4_B8_sub_20, c4_B8_sub_21, c4_B8_sub_22, c4_B8_bot_s0_3, c4_B8_sub_24⟩
