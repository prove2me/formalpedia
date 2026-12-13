-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:41.76162+00:00
-- url     : https://prove2.me/submissions/f35fc78b-4fe4-4563-8842-b7dca278a7e4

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_5_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11373991 11373991) (.lf 11460809 15771612)) (.spT (.lf 11336719 11336719) (.lf 11432787 15726778))) (.lf 15303496 21080760)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11299787 11299787) (.lf 11402269 15682159)) (.spT (.lf 11263191 11263191) (.lf 11369090 15637921))) (.lf 15258749 20991265)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p2 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11226926 11226926) (.lf 11346820 15595553)) (.spT (.lf 11190989 11190989) (.lf 11313771 15551488))) (.lf 15199289 20917021)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11155374 11155374) (.lf 11291610 15516442)) (.spT (.lf 11120078 11120078) (.lf 11258690 15472548))) (.lf 15140033 20828136)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p4 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11085096 11085096) (.lf 11236505 15436229)) (.spT (.lf 11050423 11050423) (.lf 11203682 15392465))) (.lf 15095487 20754177)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p5 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11016056 11016056) (.lf 11171934 15348379)) (.spT (.lf 10981991 10981991) (.lf 11150366 15305244))) (.lf 15036635 20665900)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p6 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10948224 10948224) (.lf 11139288 15269177)) (.spT (.lf 10914751 10914751) (.lf 11096279 15226168))) (.lf 14992697 20592664)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p7 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10881568 10881568) (.lf 11069142 15196251)) (.spT (.lf 10848671 10848671) (.lf 11047711 15153389))) (.lf 14941552 20512294)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p8 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10816057 10816057) (.lf 11015996 15112726)) (.spT (.lf 10783722 10783722) (.lf 10994647 15080703))) (.lf 14884222 20440395)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p9 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10751662 10751662) (.lf 10967760 15040444)) (.spT (.lf 10719875 10719875) (.lf 10946484 15008530))) (.lf 14833422 20360567)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p10 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8953333 12276580) (.lf 10914539 14962580)) (.spT (.lf 8935931 12249980) (.lf 10893325 14930759))) (.lf 14790134 20288392)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p11 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8918453 12219909) (.lf 10872018 14895445)) (.spT (.lf 8892426 12185414) (.lf 10840291 14853142))) (.lf 14746846 20216245)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p12 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8879361 12156673) (.lf 10824364 14820481)) (.spT (.lf 8853398 12122262) (.lf 10792714 14778281))) (.lf 14710827 20158813)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p13 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8819397 12072791) (.lf 10776925 14745974)) (.spT (.lf 8797887 12047769) (.lf 10750639 14714431))) (.lf 14660644 20087123)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p14 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8776478 11998567) (.lf 10724480 14679687)) (.spT (.lf 8759320 11972359) (.lf 10703513 14648237))) (.lf 14617822 20015718)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_5_p15 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8721373 11939564) (.lf 10682638 14610224)) (.spT (.lf 8700038 11893926) (.lf 10656506 14578866))) (.lf 14575038 19951543)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_5 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11373991 11373991) (.lf 11460809 15771612)) (.spT (.lf 11336719 11336719) (.lf 11432787 15726778))) (.lf 15303496 21080760)) (.spT (.spC (.spT (.lf 11299787 11299787) (.lf 11402269 15682159)) (.spT (.lf 11263191 11263191) (.lf 11369090 15637921))) (.lf 15258749 20991265))) (.spC (.spT (.spC (.spT (.lf 11226926 11226926) (.lf 11346820 15595553)) (.spT (.lf 11190989 11190989) (.lf 11313771 15551488))) (.lf 15199289 20917021)) (.spT (.spC (.spT (.lf 11155374 11155374) (.lf 11291610 15516442)) (.spT (.lf 11120078 11120078) (.lf 11258690 15472548))) (.lf 15140033 20828136)))) (.spC (.spC (.spT (.spC (.spT (.lf 11085096 11085096) (.lf 11236505 15436229)) (.spT (.lf 11050423 11050423) (.lf 11203682 15392465))) (.lf 15095487 20754177)) (.spT (.spC (.spT (.lf 11016056 11016056) (.lf 11171934 15348379)) (.spT (.lf 10981991 10981991) (.lf 11150366 15305244))) (.lf 15036635 20665900))) (.spC (.spT (.spC (.spT (.lf 10948224 10948224) (.lf 11139288 15269177)) (.spT (.lf 10914751 10914751) (.lf 11096279 15226168))) (.lf 14992697 20592664)) (.spT (.spC (.spT (.lf 10881568 10881568) (.lf 11069142 15196251)) (.spT (.lf 10848671 10848671) (.lf 11047711 15153389))) (.lf 14941552 20512294))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10816057 10816057) (.lf 11015996 15112726)) (.spT (.lf 10783722 10783722) (.lf 10994647 15080703))) (.lf 14884222 20440395)) (.spT (.spC (.spT (.lf 10751662 10751662) (.lf 10967760 15040444)) (.spT (.lf 10719875 10719875) (.lf 10946484 15008530))) (.lf 14833422 20360567))) (.spC (.spT (.spC (.spT (.lf 8953333 12276580) (.lf 10914539 14962580)) (.spT (.lf 8935931 12249980) (.lf 10893325 14930759))) (.lf 14790134 20288392)) (.spT (.spC (.spT (.lf 8918453 12219909) (.lf 10872018 14895445)) (.spT (.lf 8892426 12185414) (.lf 10840291 14853142))) (.lf 14746846 20216245)))) (.spC (.spC (.spT (.spC (.spT (.lf 8879361 12156673) (.lf 10824364 14820481)) (.spT (.lf 8853398 12122262) (.lf 10792714 14778281))) (.lf 14710827 20158813)) (.spT (.spC (.spT (.lf 8819397 12072791) (.lf 10776925 14745974)) (.spT (.lf 8797887 12047769) (.lf 10750639 14714431))) (.lf 14660644 20087123))) (.spC (.spT (.spC (.spT (.lf 8776478 11998567) (.lf 10724480 14679687)) (.spT (.lf 8759320 11972359) (.lf 10703513 14648237))) (.lf 14617822 20015718)) (.spT (.spC (.spT (.lf 8721373 11939564) (.lf 10682638 14610224)) (.spT (.lf 8700038 11893926) (.lf 10656506 14578866))) (.lf 14575038 19951543)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p0 c4_B4_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p2 c4_B4_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p4 c4_B4_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p6 c4_B4_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p8 c4_B4_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p10 c4_B4_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p12 c4_B4_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B4_sub_5_p14 c4_B4_sub_5_p15))))

private theorem c4_B4_sub_6_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34945525 49531391) (.lf 34945525 49531391)) (.spC (.lf 34269596 48449904) (.lf 34269596 48449904))) (.spC (.spC (.lf 33675245 47523545) (.lf 33675245 47523545)) (.spC (.lf 33218410 46740400) (.lf 33218410 46740400)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_6_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32775959 45981846) (.lf 32775959 45981846)) (.spC (.lf 32394103 45345420) (.lf 32394103 45345420))) (.spC (.spC (.lf 32078598 44778299) (.lf 32078598 44778299)) (.spC (.lf 31767155 44279990) (.lf 31767155 44279990)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_6_p2 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31481149 43792737) (.lf 31481149 43792737)) (.spC (.lf 31236160 43394629) (.lf 31236160 43394629))) (.spC (.spC (.lf 31023871 43000141) (.lf 31023871 43000141)) (.spC (.lf 30812413 42637642) (.lf 30812413 42637642)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_6_p3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30632547 42337626) (.lf 30632547 42337626)) (.spC (.lf 30483265 42039063) (.lf 30483265 42039063))) (.spC (.spC (.lf 30335143 41772328) (.lf 30335143 41772328)) (.spC (.lf 30216878 41506230) (.lf 30216878 41506230)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_6 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34945525 49531391) (.lf 34945525 49531391)) (.spC (.lf 34269596 48449904) (.lf 34269596 48449904))) (.spC (.spC (.lf 33675245 47523545) (.lf 33675245 47523545)) (.spC (.lf 33218410 46740400) (.lf 33218410 46740400)))) (.spC (.spC (.spC (.lf 32775959 45981846) (.lf 32775959 45981846)) (.spC (.lf 32394103 45345420) (.lf 32394103 45345420))) (.spC (.spC (.lf 32078598 44778299) (.lf 32078598 44778299)) (.spC (.lf 31767155 44279990) (.lf 31767155 44279990))))) (.spC (.spC (.spC (.spC (.lf 31481149 43792737) (.lf 31481149 43792737)) (.spC (.lf 31236160 43394629) (.lf 31236160 43394629))) (.spC (.spC (.lf 31023871 43000141) (.lf 31023871 43000141)) (.spC (.lf 30812413 42637642) (.lf 30812413 42637642)))) (.spC (.spC (.spC (.lf 30632547 42337626) (.lf 30632547 42337626)) (.spC (.lf 30483265 42039063) (.lf 30483265 42039063))) (.spC (.spC (.lf 30335143 41772328) (.lf 30335143 41772328)) (.spC (.lf 30216878 41506230) (.lf 30216878 41506230)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B4_sub_6_p0 c4_B4_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B4_sub_6_p2 c4_B4_sub_6_p3))

private theorem c4_B4_sub_7_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 56935595 80941344) (.spC (.lf 56601988 80496534) (.lf 56601988 80496534))) (.spC (.spC (.lf 56106955 79505393) (.lf 56106955 79505393)) (.spC (.lf 55725275 78742033) (.lf 55725275 78742033)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_7_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 55299325 77994962) (.lf 55299325 77994962)) (.spC (.lf 54976567 77349444) (.lf 54976567 77349444))) (.spC (.spC (.lf 54708124 76813606) (.lf 54708124 76813606)) (.spC (.lf 54441775 76334178) (.lf 54441775 76334178)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_7_p2 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 54238492 75873085) (.lf 54238492 75873085)) (.spC (.lf 54079900 75503037) (.lf 54079900 75503037))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_7_p3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 53921566 75133556) (.lf 53921566 75133556)) (.spC (.lf 53816353 74817917) (.spT (.lf 55258861 55258861) (.lf 53790075 74765362)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_7_p4 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55156126 55156126) (.lf 53712367 74610148)) (.spT (.lf 55059098 55059098) (.lf 53659913 74479015))) (.spC (.spT (.lf 54967454 54967454) (.lf 53607562 74348035)) (.spT (.lf 54880892 54880892) (.lf 53581387 74243332)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_7_p5 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54799135 54799135) (.lf 53529035 74112326)) (.spT (.lf 54721923 54721923) (.lf 53502898 74007777))) (.spC (.spT (.lf 54649013 54649013) (.lf 53476786 73903292)) (.spT (.lf 54580180 54580180) (.lf 53450675 73824957)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_7 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 56935595 80941344) (.spC (.lf 56601988 80496534) (.lf 56601988 80496534))) (.spC (.spC (.lf 56106955 79505393) (.lf 56106955 79505393)) (.spC (.lf 55725275 78742033) (.lf 55725275 78742033)))) (.spC (.spC (.spC (.lf 55299325 77994962) (.lf 55299325 77994962)) (.spC (.lf 54976567 77349444) (.lf 54976567 77349444))) (.spC (.spC (.lf 54708124 76813606) (.lf 54708124 76813606)) (.spC (.lf 54441775 76334178) (.lf 54441775 76334178))))) (.spC (.spC (.spC (.spC (.lf 54238492 75873085) (.lf 54238492 75873085)) (.spC (.lf 54079900 75503037) (.lf 54079900 75503037))) (.spC (.spC (.lf 53921566 75133556) (.lf 53921566 75133556)) (.spC (.lf 53816353 74817917) (.spT (.lf 55258861 55258861) (.lf 53790075 74765362))))) (.spC (.spC (.spC (.spT (.lf 55156126 55156126) (.lf 53712367 74610148)) (.spT (.lf 55059098 55059098) (.lf 53659913 74479015))) (.spC (.spT (.lf 54967454 54967454) (.lf 53607562 74348035)) (.spT (.lf 54880892 54880892) (.lf 53581387 74243332)))) (.spC (.spC (.spT (.lf 54799135 54799135) (.lf 53529035 74112326)) (.spT (.lf 54721923 54721923) (.lf 53502898 74007777))) (.spC (.spT (.lf 54649013 54649013) (.lf 53476786 73903292)) (.spT (.lf 54580180 54580180) (.lf 53450675 73824957))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B4_sub_7_p0 c4_B4_sub_7_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B4_sub_7_p2 c4_B4_sub_7_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B4_sub_7_p4 c4_B4_sub_7_p5)))

private theorem c4_B4_sub_8_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87145071 124762175) (.lf 101405174 146152329)) (.spT (.lf 104808484 104808484) (.lf 101009832 144966304))) (.spC (.spT (.lf 104147568 104147568) (.lf 100566995 144081015)) (.spT (.lf 103590637 103590637) (.lf 100321830 143296485)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_8_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103120568 103120568) (.lf 100030484 142518509)) (.spT (.lf 102723698 102723698) (.lf 99835303 141932965))) (.spC (.spT (.lf 102388996 102388996) (.lf 99689345 141446343)) (.spT (.lf 102107466 102107466) (.lf 99543387 140959816)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_8_p2 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101871704 101871704) (.lf 99497292 140627102)) (.spT (.lf 101675562 101675562) (.lf 99497292 140287024))) (.spC (.spT (.lf 101513899 101513899) (.lf 99448733 139995741)) (.spT (.lf 101382384 101382384) (.lf 99497292 139752947)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_8_p3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101277343 101277343) (.lf 99497055 139559137)) (.spT (.lf 101195644 101195644) (.lf 99545661 139364712))) (.spC (.spT (.lf 101134602 101134602) (.lf 99594315 139218608)) (.spT (.lf 101091900 101091900) (.lf 99691622 139121301)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_8 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 87145071 124762175) (.lf 101405174 146152329)) (.spT (.lf 104808484 104808484) (.lf 101009832 144966304))) (.spC (.spT (.lf 104147568 104147568) (.lf 100566995 144081015)) (.spT (.lf 103590637 103590637) (.lf 100321830 143296485)))) (.spC (.spC (.spT (.lf 103120568 103120568) (.lf 100030484 142518509)) (.spT (.lf 102723698 102723698) (.lf 99835303 141932965))) (.spC (.spT (.lf 102388996 102388996) (.lf 99689345 141446343)) (.spT (.lf 102107466 102107466) (.lf 99543387 140959816))))) (.spC (.spC (.spC (.spT (.lf 101871704 101871704) (.lf 99497292 140627102)) (.spT (.lf 101675562 101675562) (.lf 99497292 140287024))) (.spC (.spT (.lf 101513899 101513899) (.lf 99448733 139995741)) (.spT (.lf 101382384 101382384) (.lf 99497292 139752947)))) (.spC (.spC (.spT (.lf 101277343 101277343) (.lf 99497055 139559137)) (.spT (.lf 101195644 101195644) (.lf 99545661 139364712))) (.spC (.spT (.lf 101134602 101134602) (.lf 99594315 139218608)) (.spT (.lf 101091900 101091900) (.lf 99691622 139121301)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B4_sub_8_p0 c4_B4_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B4_sub_8_p2 c4_B4_sub_8_p3))

private theorem c4_B4_sub_9_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 159740435 233010221) (.lf 188884764 277280088)) (.spT (.lf 194527395 194527395) (.lf 188148371 275070909))) (.spC (.spT (.lf 193865626 193865626) (.lf 188240600 273784826)) (.spT (.lf 193527354 193527354) (.lf 188608617 272864784)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_9_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 193421077 193421077) (.lf 188973579 272219537)) (.spT (.lf 193484985 193484985) (.lf 189435617 271942314))) (.spC (.spT (.lf 193676015 193676015) (.lf 190084100 271849092)) (.spT (.lf 193963383 193963383) (.lf 190734755 271849092)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_9 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 159740435 233010221) (.lf 188884764 277280088)) (.spT (.lf 194527395 194527395) (.lf 188148371 275070909))) (.spC (.spT (.lf 193865626 193865626) (.lf 188240600 273784826)) (.spT (.lf 193527354 193527354) (.lf 188608617 272864784)))) (.spC (.spC (.spT (.lf 193421077 193421077) (.lf 188973579 272219537)) (.spT (.lf 193484985 193484985) (.lf 189435617 271942314))) (.spC (.spT (.lf 193676015 193676015) (.lf 190084100 271849092)) (.spT (.lf 193963383 193963383) (.lf 190734755 271849092))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B4_sub_9_p0 c4_B4_sub_9_p1)

private theorem c4_B4_sub_10_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 303396218 456084556) (.lf 303396218 456084556)) (.lf 359580703 548788956)) (.spT (.lf 304583679 454317109) (.lf 360988064 545974234))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_10_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 305691772 452661157) (.lf 363986482 545079600)) (.spT (.lf 309257834 453410071) (.lf 367378215 545972161))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_10 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 303396218 456084556) (.lf 303396218 456084556)) (.lf 359580703 548788956)) (.spT (.lf 304583679 454317109) (.lf 360988064 545974234))) (.spC (.spT (.lf 305691772 452661157) (.lf 363986482 545079600)) (.spT (.lf 309257834 453410071) (.lf 367378215 545972161)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B4_sub_10_p0 c4_B4_sub_10_p1)

theorem c4_B4_sub_11 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 578775564 929803770) (.lf 578775564 929803770)) (.lf 685956224 1128087992)) (.spT (.lf 589609787 928821721) (.lf 698796784 1128087992))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_12 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1100114911 1969774484) (.lf 1100114911 1969774484)) (.lf 1280133715 2399819404)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11373991 11373991) (.lf 11460809 15771612)) (.spT (.lf 11336719 11336719) (.lf 11432787 15726778))) (.lf 15303496 21080760)) (.spT (.spC (.spT (.lf 11299787 11299787) (.lf 11402269 15682159)) (.spT (.lf 11263191 11263191) (.lf 11369090 15637921))) (.lf 15258749 20991265))) (.spC (.spT (.spC (.spT (.lf 11226926 11226926) (.lf 11346820 15595553)) (.spT (.lf 11190989 11190989) (.lf 11313771 15551488))) (.lf 15199289 20917021)) (.spT (.spC (.spT (.lf 11155374 11155374) (.lf 11291610 15516442)) (.spT (.lf 11120078 11120078) (.lf 11258690 15472548))) (.lf 15140033 20828136)))) (.spC (.spC (.spT (.spC (.spT (.lf 11085096 11085096) (.lf 11236505 15436229)) (.spT (.lf 11050423 11050423) (.lf 11203682 15392465))) (.lf 15095487 20754177)) (.spT (.spC (.spT (.lf 11016056 11016056) (.lf 11171934 15348379)) (.spT (.lf 10981991 10981991) (.lf 11150366 15305244))) (.lf 15036635 20665900))) (.spC (.spT (.spC (.spT (.lf 10948224 10948224) (.lf 11139288 15269177)) (.spT (.lf 10914751 10914751) (.lf 11096279 15226168))) (.lf 14992697 20592664)) (.spT (.spC (.spT (.lf 10881568 10881568) (.lf 11069142 15196251)) (.spT (.lf 10848671 10848671) (.lf 11047711 15153389))) (.lf 14941552 20512294))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10816057 10816057) (.lf 11015996 15112726)) (.spT (.lf 10783722 10783722) (.lf 10994647 15080703))) (.lf 14884222 20440395)) (.spT (.spC (.spT (.lf 10751662 10751662) (.lf 10967760 15040444)) (.spT (.lf 10719875 10719875) (.lf 10946484 15008530))) (.lf 14833422 20360567))) (.spC (.spT (.spC (.spT (.lf 8953333 12276580) (.lf 10914539 14962580)) (.spT (.lf 8935931 12249980) (.lf 10893325 14930759))) (.lf 14790134 20288392)) (.spT (.spC (.spT (.lf 8918453 12219909) (.lf 10872018 14895445)) (.spT (.lf 8892426 12185414) (.lf 10840291 14853142))) (.lf 14746846 20216245)))) (.spC (.spC (.spT (.spC (.spT (.lf 8879361 12156673) (.lf 10824364 14820481)) (.spT (.lf 8853398 12122262) (.lf 10792714 14778281))) (.lf 14710827 20158813)) (.spT (.spC (.spT (.lf 8819397 12072791) (.lf 10776925 14745974)) (.spT (.lf 8797887 12047769) (.lf 10750639 14714431))) (.lf 14660644 20087123))) (.spC (.spT (.spC (.spT (.lf 8776478 11998567) (.lf 10724480 14679687)) (.spT (.lf 8759320 11972359) (.lf 10703513 14648237))) (.lf 14617822 20015718)) (.spT (.spC (.spT (.lf 8721373 11939564) (.lf 10682638 14610224)) (.spT (.lf 8700038 11893926) (.lf 10656506 14578866))) (.lf 14575038 19951543)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 34945525 49531391) (.lf 34945525 49531391)) (.spC (.lf 34269596 48449904) (.lf 34269596 48449904))) (.spC (.spC (.lf 33675245 47523545) (.lf 33675245 47523545)) (.spC (.lf 33218410 46740400) (.lf 33218410 46740400)))) (.spC (.spC (.spC (.lf 32775959 45981846) (.lf 32775959 45981846)) (.spC (.lf 32394103 45345420) (.lf 32394103 45345420))) (.spC (.spC (.lf 32078598 44778299) (.lf 32078598 44778299)) (.spC (.lf 31767155 44279990) (.lf 31767155 44279990))))) (.spC (.spC (.spC (.spC (.lf 31481149 43792737) (.lf 31481149 43792737)) (.spC (.lf 31236160 43394629) (.lf 31236160 43394629))) (.spC (.spC (.lf 31023871 43000141) (.lf 31023871 43000141)) (.spC (.lf 30812413 42637642) (.lf 30812413 42637642)))) (.spC (.spC (.spC (.lf 30632547 42337626) (.lf 30632547 42337626)) (.spC (.lf 30483265 42039063) (.lf 30483265 42039063))) (.spC (.spC (.lf 30335143 41772328) (.lf 30335143 41772328)) (.spC (.lf 30216878 41506230) (.lf 30216878 41506230)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 56935595 80941344) (.spC (.lf 56601988 80496534) (.lf 56601988 80496534))) (.spC (.spC (.lf 56106955 79505393) (.lf 56106955 79505393)) (.spC (.lf 55725275 78742033) (.lf 55725275 78742033)))) (.spC (.spC (.spC (.lf 55299325 77994962) (.lf 55299325 77994962)) (.spC (.lf 54976567 77349444) (.lf 54976567 77349444))) (.spC (.spC (.lf 54708124 76813606) (.lf 54708124 76813606)) (.spC (.lf 54441775 76334178) (.lf 54441775 76334178))))) (.spC (.spC (.spC (.spC (.lf 54238492 75873085) (.lf 54238492 75873085)) (.spC (.lf 54079900 75503037) (.lf 54079900 75503037))) (.spC (.spC (.lf 53921566 75133556) (.lf 53921566 75133556)) (.spC (.lf 53816353 74817917) (.spT (.lf 55258861 55258861) (.lf 53790075 74765362))))) (.spC (.spC (.spC (.spT (.lf 55156126 55156126) (.lf 53712367 74610148)) (.spT (.lf 55059098 55059098) (.lf 53659913 74479015))) (.spC (.spT (.lf 54967454 54967454) (.lf 53607562 74348035)) (.spT (.lf 54880892 54880892) (.lf 53581387 74243332)))) (.spC (.spC (.spT (.lf 54799135 54799135) (.lf 53529035 74112326)) (.spT (.lf 54721923 54721923) (.lf 53502898 74007777))) (.spC (.spT (.lf 54649013 54649013) (.lf 53476786 73903292)) (.spT (.lf 54580180 54580180) (.lf 53450675 73824957))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 87145071 124762175) (.lf 101405174 146152329)) (.spT (.lf 104808484 104808484) (.lf 101009832 144966304))) (.spC (.spT (.lf 104147568 104147568) (.lf 100566995 144081015)) (.spT (.lf 103590637 103590637) (.lf 100321830 143296485)))) (.spC (.spC (.spT (.lf 103120568 103120568) (.lf 100030484 142518509)) (.spT (.lf 102723698 102723698) (.lf 99835303 141932965))) (.spC (.spT (.lf 102388996 102388996) (.lf 99689345 141446343)) (.spT (.lf 102107466 102107466) (.lf 99543387 140959816))))) (.spC (.spC (.spC (.spT (.lf 101871704 101871704) (.lf 99497292 140627102)) (.spT (.lf 101675562 101675562) (.lf 99497292 140287024))) (.spC (.spT (.lf 101513899 101513899) (.lf 99448733 139995741)) (.spT (.lf 101382384 101382384) (.lf 99497292 139752947)))) (.spC (.spC (.spT (.lf 101277343 101277343) (.lf 99497055 139559137)) (.spT (.lf 101195644 101195644) (.lf 99545661 139364712))) (.spC (.spT (.lf 101134602 101134602) (.lf 99594315 139218608)) (.spT (.lf 101091900 101091900) (.lf 99691622 139121301)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 159740435 233010221) (.lf 188884764 277280088)) (.spT (.lf 194527395 194527395) (.lf 188148371 275070909))) (.spC (.spT (.lf 193865626 193865626) (.lf 188240600 273784826)) (.spT (.lf 193527354 193527354) (.lf 188608617 272864784)))) (.spC (.spC (.spT (.lf 193421077 193421077) (.lf 188973579 272219537)) (.spT (.lf 193484985 193484985) (.lf 189435617 271942314))) (.spC (.spT (.lf 193676015 193676015) (.lf 190084100 271849092)) (.spT (.lf 193963383 193963383) (.lf 190734755 271849092))))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 303396218 456084556) (.lf 303396218 456084556)) (.lf 359580703 548788956)) (.spT (.lf 304583679 454317109) (.lf 360988064 545974234))) (.spC (.spT (.lf 305691772 452661157) (.lf 363986482 545079600)) (.spT (.lf 309257834 453410071) (.lf 367378215 545972161)))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 578775564 929803770) (.lf 578775564 929803770)) (.lf 685956224 1128087992)) (.spT (.lf 589609787 928821721) (.lf 698796784 1128087992))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1100114911 1969774484) (.lf 1100114911 1969774484)) (.lf 1280133715 2399819404)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B4_sub_5, c4_B4_sub_6, c4_B4_sub_7, c4_B4_sub_8, c4_B4_sub_9, c4_B4_sub_10, c4_B4_sub_11, c4_B4_sub_12, c4_B4_bot_s0_2⟩
