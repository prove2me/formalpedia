-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:24.830846+00:00
-- url     : https://prove2.me/submissions/2940e67a-dcf4-4863-a1a4-6938ce73c256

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_6_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10440223 10440223) (.lf 11828175 13272837)) (.spT (.lf 10406011 10406011) (.lf 11799410 13238319))) (.lf 21009388 21009388)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10372111 10372111) (.lf 11764892 13201619)) (.spT (.lf 10338519 10338519) (.lf 11736225 13167218))) (.lf 20947373 20947373)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10305232 10305232) (.lf 11703087 13136096)) (.spT (.lf 10272245 10272245) (.lf 11674681 13096328))) (.lf 20886600 20886600)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10239554 10239554) (.lf 11640517 13059957)) (.spT (.lf 10207156 10207156) (.lf 11617870 13031648))) (.lf 20827035 20827035)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10175045 10175045) (.lf 11583801 12997628)) (.spT (.lf 10143219 10143219) (.lf 11561242 12963790))) (.lf 20768647 20768647)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10111674 10111674) (.lf 11527437 12927552)) (.spT (.lf 10080405 10080405) (.lf 11504945 12893813))) (.lf 20711402 20711402)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10049410 10049410) (.lf 11471315 12860267)) (.spT (.lf 10018685 10018685) (.lf 11448910 12832261))) (.lf 20655271 20655271)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9988226 9988226) (.lf 11421019 12798561)) (.spT (.lf 9958030 9958030) (.lf 11387526 12765068))) (.lf 20600224 20600224)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p8 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9928094 9928094) (.lf 11359844 12731621)) (.spT (.lf 9898413 9898413) (.lf 11326465 12698242))) (.lf 20546233 20546233)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p9 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9868986 9868986) (.lf 11311619 12677858)) (.spT (.lf 9839808 9839808) (.lf 11284190 12644943))) (.lf 20493270 20493270)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p10 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9810876 9810876) (.lf 11250539 12609607)) (.spT (.lf 9782188 9782188) (.lf 11228544 12576614))) (.lf 20441309 20441309)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p11 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9753740 9753740) (.lf 11207347 12554397)) (.spT (.lf 9725530 9725530) (.lf 11174641 12521691))) (.lf 20390325 20390325)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p12 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9697554 9697554) (.lf 11152893 12494281)) (.spT (.lf 9669810 9669810) (.lf 11125731 12461686))) (.lf 20340291 20340291)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p13 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9108764 10183963) (.lf 11104017 12439466)) (.spT (.lf 9090991 10155864) (.lf 11082351 12406967))) (.lf 20291186 20291186)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p14 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9068833 10131194) (.lf 11055339 12376809)) (.spT (.lf 9008019 10108589) (.lf 11033746 12349819))) (.lf 20242984 20242984)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_6_p15 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8986049 10041728) (.lf 11006835 12320487)) (.spT (.lf 8964078 10020388) (.lf 10979923 12293575))) (.lf 20195665 20195665)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10440223 10440223) (.lf 11828175 13272837)) (.spT (.lf 10406011 10406011) (.lf 11799410 13238319))) (.lf 21009388 21009388)) (.spT (.spC (.spT (.lf 10372111 10372111) (.lf 11764892 13201619)) (.spT (.lf 10338519 10338519) (.lf 11736225 13167218))) (.lf 20947373 20947373))) (.spC (.spT (.spC (.spT (.lf 10305232 10305232) (.lf 11703087 13136096)) (.spT (.lf 10272245 10272245) (.lf 11674681 13096328))) (.lf 20886600 20886600)) (.spT (.spC (.spT (.lf 10239554 10239554) (.lf 11640517 13059957)) (.spT (.lf 10207156 10207156) (.lf 11617870 13031648))) (.lf 20827035 20827035)))) (.spC (.spC (.spT (.spC (.spT (.lf 10175045 10175045) (.lf 11583801 12997628)) (.spT (.lf 10143219 10143219) (.lf 11561242 12963790))) (.lf 20768647 20768647)) (.spT (.spC (.spT (.lf 10111674 10111674) (.lf 11527437 12927552)) (.spT (.lf 10080405 10080405) (.lf 11504945 12893813))) (.lf 20711402 20711402))) (.spC (.spT (.spC (.spT (.lf 10049410 10049410) (.lf 11471315 12860267)) (.spT (.lf 10018685 10018685) (.lf 11448910 12832261))) (.lf 20655271 20655271)) (.spT (.spC (.spT (.lf 9988226 9988226) (.lf 11421019 12798561)) (.spT (.lf 9958030 9958030) (.lf 11387526 12765068))) (.lf 20600224 20600224))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9928094 9928094) (.lf 11359844 12731621)) (.spT (.lf 9898413 9898413) (.lf 11326465 12698242))) (.lf 20546233 20546233)) (.spT (.spC (.spT (.lf 9868986 9868986) (.lf 11311619 12677858)) (.spT (.lf 9839808 9839808) (.lf 11284190 12644943))) (.lf 20493270 20493270))) (.spC (.spT (.spC (.spT (.lf 9810876 9810876) (.lf 11250539 12609607)) (.spT (.lf 9782188 9782188) (.lf 11228544 12576614))) (.lf 20441309 20441309)) (.spT (.spC (.spT (.lf 9753740 9753740) (.lf 11207347 12554397)) (.spT (.lf 9725530 9725530) (.lf 11174641 12521691))) (.lf 20390325 20390325)))) (.spC (.spC (.spT (.spC (.spT (.lf 9697554 9697554) (.lf 11152893 12494281)) (.spT (.lf 9669810 9669810) (.lf 11125731 12461686))) (.lf 20340291 20340291)) (.spT (.spC (.spT (.lf 9108764 10183963) (.lf 11104017 12439466)) (.spT (.lf 9090991 10155864) (.lf 11082351 12406967))) (.lf 20291186 20291186))) (.spC (.spT (.spC (.spT (.lf 9068833 10131194) (.lf 11055339 12376809)) (.spT (.lf 9008019 10108589) (.lf 11033746 12349819))) (.lf 20242984 20242984)) (.spT (.spC (.spT (.lf 8986049 10041728) (.lf 11006835 12320487)) (.spT (.lf 8964078 10020388) (.lf 10979923 12293575))) (.lf 20195665 20195665)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p0 c4_B1b_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p2 c4_B1b_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p4 c4_B1b_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p6 c4_B1b_sub_6_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p8 c4_B1b_sub_6_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p10 c4_B1b_sub_6_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p12 c4_B1b_sub_6_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B1b_sub_6_p14 c4_B1b_sub_6_p15))))

private theorem c4_B1b_sub_7_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 32714937 37293042) (.lf 32714937 37293042)) (.lf 36572156 41721701)) (.lf 36465324 41614869)) (.lf 36252905 41367047)) (.spC (.lf 35550329 40523956) (.lf 35550329 40523956))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35002805 39803614) (.lf 35002805 39803614)) (.spC (.lf 34460125 39159182) (.lf 34460125 39159182))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33966064 38568355) (.lf 33966064 38568355)) (.spC (.lf 33570342 38073704) (.lf 33570342 38073704))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33179391 37618039) (.spC (.lf 33082186 37488432) (.lf 33082186 37488432))) (.spC (.spC (.lf 32921560 37295845) (.lf 32921560 37295845)) (.spC (.lf 32761280 37103508) (.lf 32761280 37103508)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32631042 36915355) (.lf 32631042 36915355)) (.spC (.lf 32472177 36724716) (.lf 32440465 36693004))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32345578 36566468) (.spT (.lf 30204036 30204036) (.lf 32298197 36519087))) (.spC (.spT (.lf 30130101 30130101) (.lf 32235207 36440303)) (.spT (.lf 30057910 30057910) (.lf 32188010 36377374)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29987408 29987408) (.lf 32109540 36283385)) (.spT (.lf 29918543 29918543) (.lf 32062551 36220732))) (.spC (.spT (.lf 29851267 29851267) (.lf 31999951 36158095)) (.spT (.lf 29785532 29785532) (.lf 31937513 36080046)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29721292 29721292) (.lf 31875347 36002301)) (.spT (.lf 29658505 29658505) (.lf 31828700 35940105))) (.spC (.spT (.lf 29597126 29597126) (.lf 31782053 35877940)) (.spT (.lf 29537117 29537117) (.lf 31720039 35800423)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p8 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29478437 29478437) (.lf 31674425 35739794)) (.spT (.lf 29421050 29421050) (.lf 31628072 35677990))) (.spC (.spT (.lf 29364919 29364919) (.lf 31566381 35616292)) (.spT (.lf 29310009 29310009) (.lf 31535555 35570052)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p9 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29256286 29256286) (.lf 31489375 35508504)) (.spT (.lf 29203719 29203719) (.lf 31443293 35447061))) (.spC (.spT (.lf 29152276 29152276) (.lf 31397285 35401077)) (.spT (.lf 29101927 29101927) (.lf 31351316 35355107)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p10 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29052642 29052642) (.lf 31321093 35294356)) (.spT (.lf 29004394 29004394) (.lf 31275257 35233242))) (.spC (.spT (.lf 28957155 28957155) (.lf 31229496 35187488)) (.spT (.lf 28910900 28910900) (.lf 31199013 35141764)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_7_p11 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28865602 28865602) (.lf 31153244 35095951)) (.spT (.lf 28821237 28821237) (.lf 31122836 35050338))) (.spC (.spT (.lf 28777783 28777783) (.lf 31077283 34989596)) (.spT (.lf 28735215 28735215) (.lf 31046934 34959247)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 32714937 37293042) (.lf 32714937 37293042)) (.lf 36572156 41721701)) (.lf 36465324 41614869)) (.lf 36252905 41367047)) (.spC (.lf 35550329 40523956) (.lf 35550329 40523956))) (.spC (.spC (.lf 35002805 39803614) (.lf 35002805 39803614)) (.spC (.lf 34460125 39159182) (.lf 34460125 39159182)))) (.spC (.spC (.spC (.lf 33966064 38568355) (.lf 33966064 38568355)) (.spC (.lf 33570342 38073704) (.lf 33570342 38073704))) (.spC (.spC (.lf 33179391 37618039) (.spC (.lf 33082186 37488432) (.lf 33082186 37488432))) (.spC (.spC (.lf 32921560 37295845) (.lf 32921560 37295845)) (.spC (.lf 32761280 37103508) (.lf 32761280 37103508)))))) (.spC (.spC (.spC (.spC (.spC (.lf 32631042 36915355) (.lf 32631042 36915355)) (.spC (.lf 32472177 36724716) (.lf 32440465 36693004))) (.spC (.spC (.lf 32345578 36566468) (.spT (.lf 30204036 30204036) (.lf 32298197 36519087))) (.spC (.spT (.lf 30130101 30130101) (.lf 32235207 36440303)) (.spT (.lf 30057910 30057910) (.lf 32188010 36377374))))) (.spC (.spC (.spC (.spT (.lf 29987408 29987408) (.lf 32109540 36283385)) (.spT (.lf 29918543 29918543) (.lf 32062551 36220732))) (.spC (.spT (.lf 29851267 29851267) (.lf 31999951 36158095)) (.spT (.lf 29785532 29785532) (.lf 31937513 36080046)))) (.spC (.spC (.spT (.lf 29721292 29721292) (.lf 31875347 36002301)) (.spT (.lf 29658505 29658505) (.lf 31828700 35940105))) (.spC (.spT (.lf 29597126 29597126) (.lf 31782053 35877940)) (.spT (.lf 29537117 29537117) (.lf 31720039 35800423)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29478437 29478437) (.lf 31674425 35739794)) (.spT (.lf 29421050 29421050) (.lf 31628072 35677990))) (.spC (.spT (.lf 29364919 29364919) (.lf 31566381 35616292)) (.spT (.lf 29310009 29310009) (.lf 31535555 35570052)))) (.spC (.spC (.spT (.lf 29256286 29256286) (.lf 31489375 35508504)) (.spT (.lf 29203719 29203719) (.lf 31443293 35447061))) (.spC (.spT (.lf 29152276 29152276) (.lf 31397285 35401077)) (.spT (.lf 29101927 29101927) (.lf 31351316 35355107))))) (.spC (.spC (.spC (.spT (.lf 29052642 29052642) (.lf 31321093 35294356)) (.spT (.lf 29004394 29004394) (.lf 31275257 35233242))) (.spC (.spT (.lf 28957155 28957155) (.lf 31229496 35187488)) (.spT (.lf 28910900 28910900) (.lf 31199013 35141764)))) (.spC (.spC (.spT (.lf 28865602 28865602) (.lf 31153244 35095951)) (.spT (.lf 28821237 28821237) (.lf 31122836 35050338))) (.spC (.spT (.lf 28777783 28777783) (.lf 31077283 34989596)) (.spT (.lf 28735215 28735215) (.lf 31046934 34959247)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B1b_sub_7_p0 c4_B1b_sub_7_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B1b_sub_7_p2 c4_B1b_sub_7_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B1b_sub_7_p4 c4_B1b_sub_7_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B1b_sub_7_p6 c4_B1b_sub_7_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B1b_sub_7_p8 c4_B1b_sub_7_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B1b_sub_7_p10 c4_B1b_sub_7_p11))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10440223 10440223) (.lf 11828175 13272837)) (.spT (.lf 10406011 10406011) (.lf 11799410 13238319))) (.lf 21009388 21009388)) (.spT (.spC (.spT (.lf 10372111 10372111) (.lf 11764892 13201619)) (.spT (.lf 10338519 10338519) (.lf 11736225 13167218))) (.lf 20947373 20947373))) (.spC (.spT (.spC (.spT (.lf 10305232 10305232) (.lf 11703087 13136096)) (.spT (.lf 10272245 10272245) (.lf 11674681 13096328))) (.lf 20886600 20886600)) (.spT (.spC (.spT (.lf 10239554 10239554) (.lf 11640517 13059957)) (.spT (.lf 10207156 10207156) (.lf 11617870 13031648))) (.lf 20827035 20827035)))) (.spC (.spC (.spT (.spC (.spT (.lf 10175045 10175045) (.lf 11583801 12997628)) (.spT (.lf 10143219 10143219) (.lf 11561242 12963790))) (.lf 20768647 20768647)) (.spT (.spC (.spT (.lf 10111674 10111674) (.lf 11527437 12927552)) (.spT (.lf 10080405 10080405) (.lf 11504945 12893813))) (.lf 20711402 20711402))) (.spC (.spT (.spC (.spT (.lf 10049410 10049410) (.lf 11471315 12860267)) (.spT (.lf 10018685 10018685) (.lf 11448910 12832261))) (.lf 20655271 20655271)) (.spT (.spC (.spT (.lf 9988226 9988226) (.lf 11421019 12798561)) (.spT (.lf 9958030 9958030) (.lf 11387526 12765068))) (.lf 20600224 20600224))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9928094 9928094) (.lf 11359844 12731621)) (.spT (.lf 9898413 9898413) (.lf 11326465 12698242))) (.lf 20546233 20546233)) (.spT (.spC (.spT (.lf 9868986 9868986) (.lf 11311619 12677858)) (.spT (.lf 9839808 9839808) (.lf 11284190 12644943))) (.lf 20493270 20493270))) (.spC (.spT (.spC (.spT (.lf 9810876 9810876) (.lf 11250539 12609607)) (.spT (.lf 9782188 9782188) (.lf 11228544 12576614))) (.lf 20441309 20441309)) (.spT (.spC (.spT (.lf 9753740 9753740) (.lf 11207347 12554397)) (.spT (.lf 9725530 9725530) (.lf 11174641 12521691))) (.lf 20390325 20390325)))) (.spC (.spC (.spT (.spC (.spT (.lf 9697554 9697554) (.lf 11152893 12494281)) (.spT (.lf 9669810 9669810) (.lf 11125731 12461686))) (.lf 20340291 20340291)) (.spT (.spC (.spT (.lf 9108764 10183963) (.lf 11104017 12439466)) (.spT (.lf 9090991 10155864) (.lf 11082351 12406967))) (.lf 20291186 20291186))) (.spC (.spT (.spC (.spT (.lf 9068833 10131194) (.lf 11055339 12376809)) (.spT (.lf 9008019 10108589) (.lf 11033746 12349819))) (.lf 20242984 20242984)) (.spT (.spC (.spT (.lf 8986049 10041728) (.lf 11006835 12320487)) (.spT (.lf 8964078 10020388) (.lf 10979923 12293575))) (.lf 20195665 20195665)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 32714937 37293042) (.lf 32714937 37293042)) (.lf 36572156 41721701)) (.lf 36465324 41614869)) (.lf 36252905 41367047)) (.spC (.lf 35550329 40523956) (.lf 35550329 40523956))) (.spC (.spC (.lf 35002805 39803614) (.lf 35002805 39803614)) (.spC (.lf 34460125 39159182) (.lf 34460125 39159182)))) (.spC (.spC (.spC (.lf 33966064 38568355) (.lf 33966064 38568355)) (.spC (.lf 33570342 38073704) (.lf 33570342 38073704))) (.spC (.spC (.lf 33179391 37618039) (.spC (.lf 33082186 37488432) (.lf 33082186 37488432))) (.spC (.spC (.lf 32921560 37295845) (.lf 32921560 37295845)) (.spC (.lf 32761280 37103508) (.lf 32761280 37103508)))))) (.spC (.spC (.spC (.spC (.spC (.lf 32631042 36915355) (.lf 32631042 36915355)) (.spC (.lf 32472177 36724716) (.lf 32440465 36693004))) (.spC (.spC (.lf 32345578 36566468) (.spT (.lf 30204036 30204036) (.lf 32298197 36519087))) (.spC (.spT (.lf 30130101 30130101) (.lf 32235207 36440303)) (.spT (.lf 30057910 30057910) (.lf 32188010 36377374))))) (.spC (.spC (.spC (.spT (.lf 29987408 29987408) (.lf 32109540 36283385)) (.spT (.lf 29918543 29918543) (.lf 32062551 36220732))) (.spC (.spT (.lf 29851267 29851267) (.lf 31999951 36158095)) (.spT (.lf 29785532 29785532) (.lf 31937513 36080046)))) (.spC (.spC (.spT (.lf 29721292 29721292) (.lf 31875347 36002301)) (.spT (.lf 29658505 29658505) (.lf 31828700 35940105))) (.spC (.spT (.lf 29597126 29597126) (.lf 31782053 35877940)) (.spT (.lf 29537117 29537117) (.lf 31720039 35800423)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29478437 29478437) (.lf 31674425 35739794)) (.spT (.lf 29421050 29421050) (.lf 31628072 35677990))) (.spC (.spT (.lf 29364919 29364919) (.lf 31566381 35616292)) (.spT (.lf 29310009 29310009) (.lf 31535555 35570052)))) (.spC (.spC (.spT (.lf 29256286 29256286) (.lf 31489375 35508504)) (.spT (.lf 29203719 29203719) (.lf 31443293 35447061))) (.spC (.spT (.lf 29152276 29152276) (.lf 31397285 35401077)) (.spT (.lf 29101927 29101927) (.lf 31351316 35355107))))) (.spC (.spC (.spC (.spT (.lf 29052642 29052642) (.lf 31321093 35294356)) (.spT (.lf 29004394 29004394) (.lf 31275257 35233242))) (.spC (.spT (.lf 28957155 28957155) (.lf 31229496 35187488)) (.spT (.lf 28910900 28910900) (.lf 31199013 35141764)))) (.spC (.spC (.spT (.lf 28865602 28865602) (.lf 31153244 35095951)) (.spT (.lf 28821237 28821237) (.lf 31122836 35050338))) (.spC (.spT (.lf 28777783 28777783) (.lf 31077283 34989596)) (.spT (.lf 28735215 28735215) (.lf 31046934 34959247)))))))) = true) :=
  ⟨c4_B1b_sub_6, c4_B1b_sub_7⟩
