-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:43.109819+00:00
-- url     : https://prove2.me/submissions/e4d4309b-7b5d-43f5-bd8f-73e5196cab7f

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

theorem c4_B5_sub_103 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 469696198 522995565) (.spT (.lf 421426485 467429851) (.lf 466026696 517491313))) (.lf 643657753 723051353)) (.spT (.spC (.lf 458815205 500570309) (.spT (.lf 413364944 447982564) (.lf 456126835 496089691))) (.lf 628746762 691743311))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_104 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 814707813 920376579) (.lf 898987932 1018703384)) (.spT (.lf 797440403 879995739) (.lf 879934238 972801303))) (.spC (.lf 1207118884 1366353110) (.lf 1207118884 1366353110))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_105 :
    evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1509808977 1716936642) (.lf 1793704683 2058901923)) (.spT (.lf 2050270172 2374575208) (.spC (.lf 2291442652 2672370792) (.lf 2291442652 2672370792)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_107_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18917765 18917765) (.lf 20245714 21657273)) (.spT (.lf 18902385 18902385) (.lf 20225904 21637463))) (.lf 31386760 33605696)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18887155 18887155) (.lf 20206152 21607226)) (.spT (.lf 18872074 18872074) (.lf 20206152 21587435))) (.lf 31356109 33524189)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18857141 18857141) (.lf 20186472 21562762)) (.spT (.lf 18842356 18842356) (.lf 20186472 21542991))) (.lf 31325570 33468119)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18827718 18827718) (.lf 20166769 21518244)) (.spT (.lf 18813226 18813226) (.lf 20166769 21498492))) (.lf 31294993 33411981)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18798879 18798879) (.lf 20164643 21481001)) (.spT (.lf 18784677 18784677) (.lf 20145008 21461367))) (.lf 31264424 33343387)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18770620 18770620) (.lf 20137271 21436573)) (.spT (.lf 18756705 18756705) (.lf 20127414 21416859))) (.lf 31233922 33287386)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18742933 18742933) (.lf 20125297 21399247)) (.spT (.lf 18729303 18729303) (.lf 20105701 21360055))) (.lf 31203420 33218891)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18715814 18715814) (.lf 20105662 21354886)) (.spT (.lf 18702466 18702466) (.lf 20086085 21315732))) (.lf 31172978 33162999)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p8 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18689258 18689258) (.lf 20078380 21300830)) (.spT (.lf 18676189 18676189) (.lf 20068557 21281184))) (.lf 31227432 33091559)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p9 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18663259 18663259) (.lf 20068576 21263478)) (.spT (.lf 18650467 18650467) (.lf 20048939 21234023))) (.lf 31212184 33038631)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p10 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18637813 18637813) (.lf 20048997 21229034)) (.spT (.lf 18625295 18625295) (.lf 20048997 21209416))) (.lf 31081791 32982890)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p11 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18612914 18612914) (.lf 20029403 21181923)) (.spT (.lf 18600668 18600668) (.lf 20019600 21162315))) (.lf 31066615 32930040)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p12 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18588558 18588558) (.lf 20017470 21137445)) (.spT (.lf 18576582 18576582) (.lf 20017470 21137445))) (.lf 31036239 32874270)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p13 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18564740 18564740) (.lf 20007696 21109885)) (.spT (.lf 18553031 18553031) (.lf 19988214 21090403))) (.lf 31120831 32821498)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p14 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18541455 18541455) (.lf 19997936 21075353)) (.spT (.lf 18530012 18530012) (.lf 19978464 21046144))) (.lf 31005953 32681555)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_107_p15 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18518700 18518700) (.lf 19988176 21028370)) (.spT (.lf 18507520 18507520) (.lf 19968713 21008908))) (.lf 30990820 32628908)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_107 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18917765 18917765) (.lf 20245714 21657273)) (.spT (.lf 18902385 18902385) (.lf 20225904 21637463))) (.lf 31386760 33605696)) (.spT (.spC (.spT (.lf 18887155 18887155) (.lf 20206152 21607226)) (.spT (.lf 18872074 18872074) (.lf 20206152 21587435))) (.lf 31356109 33524189))) (.spC (.spT (.spC (.spT (.lf 18857141 18857141) (.lf 20186472 21562762)) (.spT (.lf 18842356 18842356) (.lf 20186472 21542991))) (.lf 31325570 33468119)) (.spT (.spC (.spT (.lf 18827718 18827718) (.lf 20166769 21518244)) (.spT (.lf 18813226 18813226) (.lf 20166769 21498492))) (.lf 31294993 33411981)))) (.spC (.spC (.spT (.spC (.spT (.lf 18798879 18798879) (.lf 20164643 21481001)) (.spT (.lf 18784677 18784677) (.lf 20145008 21461367))) (.lf 31264424 33343387)) (.spT (.spC (.spT (.lf 18770620 18770620) (.lf 20137271 21436573)) (.spT (.lf 18756705 18756705) (.lf 20127414 21416859))) (.lf 31233922 33287386))) (.spC (.spT (.spC (.spT (.lf 18742933 18742933) (.lf 20125297 21399247)) (.spT (.lf 18729303 18729303) (.lf 20105701 21360055))) (.lf 31203420 33218891)) (.spT (.spC (.spT (.lf 18715814 18715814) (.lf 20105662 21354886)) (.spT (.lf 18702466 18702466) (.lf 20086085 21315732))) (.lf 31172978 33162999))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18689258 18689258) (.lf 20078380 21300830)) (.spT (.lf 18676189 18676189) (.lf 20068557 21281184))) (.lf 31227432 33091559)) (.spT (.spC (.spT (.lf 18663259 18663259) (.lf 20068576 21263478)) (.spT (.lf 18650467 18650467) (.lf 20048939 21234023))) (.lf 31212184 33038631))) (.spC (.spT (.spC (.spT (.lf 18637813 18637813) (.lf 20048997 21229034)) (.spT (.lf 18625295 18625295) (.lf 20048997 21209416))) (.lf 31081791 32982890)) (.spT (.spC (.spT (.lf 18612914 18612914) (.lf 20029403 21181923)) (.spT (.lf 18600668 18600668) (.lf 20019600 21162315))) (.lf 31066615 32930040)))) (.spC (.spC (.spT (.spC (.spT (.lf 18588558 18588558) (.lf 20017470 21137445)) (.spT (.lf 18576582 18576582) (.lf 20017470 21137445))) (.lf 31036239 32874270)) (.spT (.spC (.spT (.lf 18564740 18564740) (.lf 20007696 21109885)) (.spT (.lf 18553031 18553031) (.lf 19988214 21090403))) (.lf 31120831 32821498))) (.spC (.spT (.spC (.spT (.lf 18541455 18541455) (.lf 19997936 21075353)) (.spT (.lf 18530012 18530012) (.lf 19978464 21046144))) (.lf 31005953 32681555)) (.spT (.spC (.spT (.lf 18518700 18518700) (.lf 19988176 21028370)) (.spT (.lf 18507520 18507520) (.lf 19968713 21008908))) (.lf 30990820 32628908)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p0 c4_B5_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p2 c4_B5_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p4 c4_B5_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p6 c4_B5_sub_107_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p8 c4_B5_sub_107_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p10 c4_B5_sub_107_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p12 c4_B5_sub_107_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B5_sub_107_p14 c4_B5_sub_107_p15))))

private theorem c4_B5_sub_108_p0 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18496471 18496471) (.lf 19951319 20986471)) (.spT (.lf 18485551 18485551) (.lf 19951319 20966930))) (.lf 30960656 32573579)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p1 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18474762 18474762) (.lf 19941582 20959087)) (.spT (.lf 18464101 18464101) (.lf 19941582 20939556))) (.lf 30945546 32521009)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p2 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18453570 18453570) (.lf 19931844 20924619)) (.spT (.lf 18443166 18443166) (.lf 19931844 20905098))) (.lf 30930436 32480895)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p3 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18432890 18432890) (.lf 19931892 20890317)) (.spT (.lf 18422742 18422742) (.lf 19912389 20861063))) (.lf 30900245 32425562)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p4 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18412720 18412720) (.lf 19922164 20855863)) (.spT (.lf 18402825 18402825) (.lf 19902671 20826623))) (.lf 30885164 32385478)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p5 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18393056 18393056) (.lf 19892953 20818768)) (.spT (.lf 18383412 18383412) (.lf 19892953 20799284))) (.lf 30870083 32333011)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p6 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18373893 18373893) (.lf 19900587 20784355)) (.spT (.lf 18364499 18364499) (.lf 19881210 20764977))) (.lf 30855018 32292978)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p7 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18355229 18355229) (.lf 19890870 20749960)) (.spT (.lf 18346083 18346083) (.lf 19871502 20730592))) (.lf 30939115 32252964)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p8 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18337060 18337060) (.lf 19881238 20722884)) (.spT (.lf 18328160 18328160) (.lf 19871559 20713204))) (.lf 30924134 32200959)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p9 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18319383 18319383) (.lf 19871531 20688513)) (.spT (.lf 18310727 18310727) (.lf 19871531 20688513))) (.lf 30909034 32160984)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p10 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18302194 18302194) (.lf 19861832 20673497)) (.spT (.lf 18293781 18293781) (.lf 19861832 20654157))) (.lf 30893949 32121030)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p11 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18285490 18285490) (.lf 19853323 20637501)) (.spT (.lf 18277320 18277320) (.lf 19853323 20618113))) (.lf 30893949 32083897)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p12 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18269269 18269269) (.lf 19852148 20602087)) (.spT (.lf 18261339 18261339) (.lf 19842483 20592421))) (.lf 30878886 32044038)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p13 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18253528 18253528) (.lf 19842455 20587077)) (.spT (.lf 18245836 18245836) (.lf 19842455 20567756))) (.lf 30814347 31954659)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p14 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18238264 18238264) (.lf 19833954 20551141)) (.spT (.lf 18230809 18230809) (.lf 19824269 20531771))) (.lf 30764886 31868078)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_108_p15 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18223473 18223473) (.lf 19815483 20517759)) (.spT (.lf 18216255 18216255) (.lf 19815483 20498351))) (.lf 30749864 31828229)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_108 :
    evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18496471 18496471) (.lf 19951319 20986471)) (.spT (.lf 18485551 18485551) (.lf 19951319 20966930))) (.lf 30960656 32573579)) (.spT (.spC (.spT (.lf 18474762 18474762) (.lf 19941582 20959087)) (.spT (.lf 18464101 18464101) (.lf 19941582 20939556))) (.lf 30945546 32521009))) (.spC (.spT (.spC (.spT (.lf 18453570 18453570) (.lf 19931844 20924619)) (.spT (.lf 18443166 18443166) (.lf 19931844 20905098))) (.lf 30930436 32480895)) (.spT (.spC (.spT (.lf 18432890 18432890) (.lf 19931892 20890317)) (.spT (.lf 18422742 18422742) (.lf 19912389 20861063))) (.lf 30900245 32425562)))) (.spC (.spC (.spT (.spC (.spT (.lf 18412720 18412720) (.lf 19922164 20855863)) (.spT (.lf 18402825 18402825) (.lf 19902671 20826623))) (.lf 30885164 32385478)) (.spT (.spC (.spT (.lf 18393056 18393056) (.lf 19892953 20818768)) (.spT (.lf 18383412 18383412) (.lf 19892953 20799284))) (.lf 30870083 32333011))) (.spC (.spT (.spC (.spT (.lf 18373893 18373893) (.lf 19900587 20784355)) (.spT (.lf 18364499 18364499) (.lf 19881210 20764977))) (.lf 30855018 32292978)) (.spT (.spC (.spT (.lf 18355229 18355229) (.lf 19890870 20749960)) (.spT (.lf 18346083 18346083) (.lf 19871502 20730592))) (.lf 30939115 32252964))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18337060 18337060) (.lf 19881238 20722884)) (.spT (.lf 18328160 18328160) (.lf 19871559 20713204))) (.lf 30924134 32200959)) (.spT (.spC (.spT (.lf 18319383 18319383) (.lf 19871531 20688513)) (.spT (.lf 18310727 18310727) (.lf 19871531 20688513))) (.lf 30909034 32160984))) (.spC (.spT (.spC (.spT (.lf 18302194 18302194) (.lf 19861832 20673497)) (.spT (.lf 18293781 18293781) (.lf 19861832 20654157))) (.lf 30893949 32121030)) (.spT (.spC (.spT (.lf 18285490 18285490) (.lf 19853323 20637501)) (.spT (.lf 18277320 18277320) (.lf 19853323 20618113))) (.lf 30893949 32083897)))) (.spC (.spC (.spT (.spC (.spT (.lf 18269269 18269269) (.lf 19852148 20602087)) (.spT (.lf 18261339 18261339) (.lf 19842483 20592421))) (.lf 30878886 32044038)) (.spT (.spC (.spT (.lf 18253528 18253528) (.lf 19842455 20587077)) (.spT (.lf 18245836 18245836) (.lf 19842455 20567756))) (.lf 30814347 31954659))) (.spC (.spT (.spC (.spT (.lf 18238264 18238264) (.lf 19833954 20551141)) (.spT (.lf 18230809 18230809) (.lf 19824269 20531771))) (.lf 30764886 31868078)) (.spT (.spC (.spT (.lf 18223473 18223473) (.lf 19815483 20517759)) (.spT (.lf 18216255 18216255) (.lf 19815483 20498351))) (.lf 30749864 31828229)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p0 c4_B5_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p2 c4_B5_sub_108_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p4 c4_B5_sub_108_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p6 c4_B5_sub_108_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p8 c4_B5_sub_108_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p10 c4_B5_sub_108_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p12 c4_B5_sub_108_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B5_sub_108_p14 c4_B5_sub_108_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 469696198 522995565) (.spT (.lf 421426485 467429851) (.lf 466026696 517491313))) (.lf 643657753 723051353)) (.spT (.spC (.lf 458815205 500570309) (.spT (.lf 413364944 447982564) (.lf 456126835 496089691))) (.lf 628746762 691743311))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 814707813 920376579) (.lf 898987932 1018703384)) (.spT (.lf 797440403 879995739) (.lf 879934238 972801303))) (.spC (.lf 1207118884 1366353110) (.lf 1207118884 1366353110))) = true) ∧
    (evalC4Tree fn4_B5_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1509808977 1716936642) (.lf 1793704683 2058901923)) (.spT (.lf 2050270172 2374575208) (.spC (.lf 2291442652 2672370792) (.lf 2291442652 2672370792)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18917765 18917765) (.lf 20245714 21657273)) (.spT (.lf 18902385 18902385) (.lf 20225904 21637463))) (.lf 31386760 33605696)) (.spT (.spC (.spT (.lf 18887155 18887155) (.lf 20206152 21607226)) (.spT (.lf 18872074 18872074) (.lf 20206152 21587435))) (.lf 31356109 33524189))) (.spC (.spT (.spC (.spT (.lf 18857141 18857141) (.lf 20186472 21562762)) (.spT (.lf 18842356 18842356) (.lf 20186472 21542991))) (.lf 31325570 33468119)) (.spT (.spC (.spT (.lf 18827718 18827718) (.lf 20166769 21518244)) (.spT (.lf 18813226 18813226) (.lf 20166769 21498492))) (.lf 31294993 33411981)))) (.spC (.spC (.spT (.spC (.spT (.lf 18798879 18798879) (.lf 20164643 21481001)) (.spT (.lf 18784677 18784677) (.lf 20145008 21461367))) (.lf 31264424 33343387)) (.spT (.spC (.spT (.lf 18770620 18770620) (.lf 20137271 21436573)) (.spT (.lf 18756705 18756705) (.lf 20127414 21416859))) (.lf 31233922 33287386))) (.spC (.spT (.spC (.spT (.lf 18742933 18742933) (.lf 20125297 21399247)) (.spT (.lf 18729303 18729303) (.lf 20105701 21360055))) (.lf 31203420 33218891)) (.spT (.spC (.spT (.lf 18715814 18715814) (.lf 20105662 21354886)) (.spT (.lf 18702466 18702466) (.lf 20086085 21315732))) (.lf 31172978 33162999))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18689258 18689258) (.lf 20078380 21300830)) (.spT (.lf 18676189 18676189) (.lf 20068557 21281184))) (.lf 31227432 33091559)) (.spT (.spC (.spT (.lf 18663259 18663259) (.lf 20068576 21263478)) (.spT (.lf 18650467 18650467) (.lf 20048939 21234023))) (.lf 31212184 33038631))) (.spC (.spT (.spC (.spT (.lf 18637813 18637813) (.lf 20048997 21229034)) (.spT (.lf 18625295 18625295) (.lf 20048997 21209416))) (.lf 31081791 32982890)) (.spT (.spC (.spT (.lf 18612914 18612914) (.lf 20029403 21181923)) (.spT (.lf 18600668 18600668) (.lf 20019600 21162315))) (.lf 31066615 32930040)))) (.spC (.spC (.spT (.spC (.spT (.lf 18588558 18588558) (.lf 20017470 21137445)) (.spT (.lf 18576582 18576582) (.lf 20017470 21137445))) (.lf 31036239 32874270)) (.spT (.spC (.spT (.lf 18564740 18564740) (.lf 20007696 21109885)) (.spT (.lf 18553031 18553031) (.lf 19988214 21090403))) (.lf 31120831 32821498))) (.spC (.spT (.spC (.spT (.lf 18541455 18541455) (.lf 19997936 21075353)) (.spT (.lf 18530012 18530012) (.lf 19978464 21046144))) (.lf 31005953 32681555)) (.spT (.spC (.spT (.lf 18518700 18518700) (.lf 19988176 21028370)) (.spT (.lf 18507520 18507520) (.lf 19968713 21008908))) (.lf 30990820 32628908)))))) = true) ∧
    (evalC4Tree fn4_B5_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18496471 18496471) (.lf 19951319 20986471)) (.spT (.lf 18485551 18485551) (.lf 19951319 20966930))) (.lf 30960656 32573579)) (.spT (.spC (.spT (.lf 18474762 18474762) (.lf 19941582 20959087)) (.spT (.lf 18464101 18464101) (.lf 19941582 20939556))) (.lf 30945546 32521009))) (.spC (.spT (.spC (.spT (.lf 18453570 18453570) (.lf 19931844 20924619)) (.spT (.lf 18443166 18443166) (.lf 19931844 20905098))) (.lf 30930436 32480895)) (.spT (.spC (.spT (.lf 18432890 18432890) (.lf 19931892 20890317)) (.spT (.lf 18422742 18422742) (.lf 19912389 20861063))) (.lf 30900245 32425562)))) (.spC (.spC (.spT (.spC (.spT (.lf 18412720 18412720) (.lf 19922164 20855863)) (.spT (.lf 18402825 18402825) (.lf 19902671 20826623))) (.lf 30885164 32385478)) (.spT (.spC (.spT (.lf 18393056 18393056) (.lf 19892953 20818768)) (.spT (.lf 18383412 18383412) (.lf 19892953 20799284))) (.lf 30870083 32333011))) (.spC (.spT (.spC (.spT (.lf 18373893 18373893) (.lf 19900587 20784355)) (.spT (.lf 18364499 18364499) (.lf 19881210 20764977))) (.lf 30855018 32292978)) (.spT (.spC (.spT (.lf 18355229 18355229) (.lf 19890870 20749960)) (.spT (.lf 18346083 18346083) (.lf 19871502 20730592))) (.lf 30939115 32252964))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18337060 18337060) (.lf 19881238 20722884)) (.spT (.lf 18328160 18328160) (.lf 19871559 20713204))) (.lf 30924134 32200959)) (.spT (.spC (.spT (.lf 18319383 18319383) (.lf 19871531 20688513)) (.spT (.lf 18310727 18310727) (.lf 19871531 20688513))) (.lf 30909034 32160984))) (.spC (.spT (.spC (.spT (.lf 18302194 18302194) (.lf 19861832 20673497)) (.spT (.lf 18293781 18293781) (.lf 19861832 20654157))) (.lf 30893949 32121030)) (.spT (.spC (.spT (.lf 18285490 18285490) (.lf 19853323 20637501)) (.spT (.lf 18277320 18277320) (.lf 19853323 20618113))) (.lf 30893949 32083897)))) (.spC (.spC (.spT (.spC (.spT (.lf 18269269 18269269) (.lf 19852148 20602087)) (.spT (.lf 18261339 18261339) (.lf 19842483 20592421))) (.lf 30878886 32044038)) (.spT (.spC (.spT (.lf 18253528 18253528) (.lf 19842455 20587077)) (.spT (.lf 18245836 18245836) (.lf 19842455 20567756))) (.lf 30814347 31954659))) (.spC (.spT (.spC (.spT (.lf 18238264 18238264) (.lf 19833954 20551141)) (.spT (.lf 18230809 18230809) (.lf 19824269 20531771))) (.lf 30764886 31868078)) (.spT (.spC (.spT (.lf 18223473 18223473) (.lf 19815483 20517759)) (.spT (.lf 18216255 18216255) (.lf 19815483 20498351))) (.lf 30749864 31828229)))))) = true) :=
  ⟨c4_B5_sub_103, c4_B5_sub_104, c4_B5_sub_105, c4_B5_bot_s2_1, c4_B5_sub_107, c4_B5_sub_108⟩
