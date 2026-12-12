-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:27:27.361984+00:00
-- url     : https://prove2.me/submissions/1351d7bf-1253-400f-828a-2f9a6e409d8e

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_5_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11436820 11436820) (.lf 13351742 13607655)) (.spT (.lf 11390946 11390946) (.lf 13312740 13562152))) (.lf 21648156 21648156)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11345563 11345563) (.lf 13273738 13517274)) (.spT (.lf 11300664 11300664) (.lf 13228501 13472038))) (.lf 21562568 21562568)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11256240 11256240) (.lf 13175291 13428644)) (.spT (.lf 11212285 11212285) (.lf 13136767 13383699))) (.lf 21478943 21478943)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11168791 11168791) (.lf 13096696 13339348)) (.spT (.lf 11125751 11125751) (.lf 13058476 13294758))) (.lf 21397216 21397216)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11083157 11083157) (.lf 13014496 13251104)) (.spT (.lf 11041003 11041003) (.lf 12976442 13213050))) (.lf 21317328 21317328)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10999281 10999281) (.lf 12932200 13170467)) (.spT (.lf 10957987 10957987) (.lf 12888019 13126286))) (.lf 21239221 21239221)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10917111 10917111) (.lf 12850310 13084699)) (.spT (.lf 10876650 10876650) (.lf 12812626 13047014))) (.lf 21162841 21162841)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10836595 10836595) (.lf 12771914 13010537)) (.spT (.lf 10796941 10796941) (.lf 12734569 12966968))) (.lf 21088134 21088134)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10757683 10757683) (.lf 12697173 12932562)) (.spT (.lf 10718813 10718813) (.lf 12660010 12889205))) (.lf 21015050 21015050)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10680327 10680327) (.lf 12621203 12855016)) (.spT (.lf 10642219 10642219) (.lf 12584299 12818112))) (.lf 20943539 20943539)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p10 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10604482 10604482) (.lf 12551787 12779829)) (.spT (.lf 10567113 10567113) (.lf 12509011 12737053))) (.lf 20873556 20873556)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p11 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10530105 10530105) (.lf 12472426 12700894)) (.spT (.lf 10493453 10493453) (.lf 12435921 12664390))) (.lf 20805054 20805054)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p12 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10457152 10457152) (.lf 12405675 12632794)) (.spT (.lf 10421198 10421198) (.lf 12369330 12590391))) (.lf 20737991 20737991)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p13 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10385584 10385584) (.lf 12331305 12556601)) (.spT (.lf 10350307 10350307) (.lf 12295178 12520474))) (.lf 20672325 20672325)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p14 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10315361 10315361) (.lf 12269335 12490994)) (.spT (.lf 10280743 10280743) (.lf 12233460 12455119))) (.lf 20608017 20608017)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_5_p15 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10246446 10246446) (.lf 12197678 12417709)) (.spT (.lf 10212468 10212468) (.lf 12161943 12387929))) (.lf 20545027 20545027)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11436820 11436820) (.lf 13351742 13607655)) (.spT (.lf 11390946 11390946) (.lf 13312740 13562152))) (.lf 21648156 21648156)) (.spT (.spC (.spT (.lf 11345563 11345563) (.lf 13273738 13517274)) (.spT (.lf 11300664 11300664) (.lf 13228501 13472038))) (.lf 21562568 21562568))) (.spC (.spT (.spC (.spT (.lf 11256240 11256240) (.lf 13175291 13428644)) (.spT (.lf 11212285 11212285) (.lf 13136767 13383699))) (.lf 21478943 21478943)) (.spT (.spC (.spT (.lf 11168791 11168791) (.lf 13096696 13339348)) (.spT (.lf 11125751 11125751) (.lf 13058476 13294758))) (.lf 21397216 21397216)))) (.spC (.spC (.spT (.spC (.spT (.lf 11083157 11083157) (.lf 13014496 13251104)) (.spT (.lf 11041003 11041003) (.lf 12976442 13213050))) (.lf 21317328 21317328)) (.spT (.spC (.spT (.lf 10999281 10999281) (.lf 12932200 13170467)) (.spT (.lf 10957987 10957987) (.lf 12888019 13126286))) (.lf 21239221 21239221))) (.spC (.spT (.spC (.spT (.lf 10917111 10917111) (.lf 12850310 13084699)) (.spT (.lf 10876650 10876650) (.lf 12812626 13047014))) (.lf 21162841 21162841)) (.spT (.spC (.spT (.lf 10836595 10836595) (.lf 12771914 13010537)) (.spT (.lf 10796941 10796941) (.lf 12734569 12966968))) (.lf 21088134 21088134))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10757683 10757683) (.lf 12697173 12932562)) (.spT (.lf 10718813 10718813) (.lf 12660010 12889205))) (.lf 21015050 21015050)) (.spT (.spC (.spT (.lf 10680327 10680327) (.lf 12621203 12855016)) (.spT (.lf 10642219 10642219) (.lf 12584299 12818112))) (.lf 20943539 20943539))) (.spC (.spT (.spC (.spT (.lf 10604482 10604482) (.lf 12551787 12779829)) (.spT (.lf 10567113 10567113) (.lf 12509011 12737053))) (.lf 20873556 20873556)) (.spT (.spC (.spT (.lf 10530105 10530105) (.lf 12472426 12700894)) (.spT (.lf 10493453 10493453) (.lf 12435921 12664390))) (.lf 20805054 20805054)))) (.spC (.spC (.spT (.spC (.spT (.lf 10457152 10457152) (.lf 12405675 12632794)) (.spT (.lf 10421198 10421198) (.lf 12369330 12590391))) (.lf 20737991 20737991)) (.spT (.spC (.spT (.lf 10385584 10385584) (.lf 12331305 12556601)) (.spT (.lf 10350307 10350307) (.lf 12295178 12520474))) (.lf 20672325 20672325))) (.spC (.spT (.spC (.spT (.lf 10315361 10315361) (.lf 12269335 12490994)) (.spT (.lf 10280743 10280743) (.lf 12233460 12455119))) (.lf 20608017 20608017)) (.spT (.spC (.spT (.lf 10246446 10246446) (.lf 12197678 12417709)) (.spT (.lf 10212468 10212468) (.lf 12161943 12387929))) (.lf 20545027 20545027)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p0 c4_B0b_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p2 c4_B0b_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p4 c4_B0b_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p6 c4_B0b_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p8 c4_B0b_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p10 c4_B0b_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p12 c4_B0b_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B0b_sub_5_p14 c4_B0b_sub_5_p15))))

private theorem c4_B0b_sub_6_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10178803 10178803) (.lf 12132184 12358312)) (.spT (.lf 10145447 10145447) (.lf 12102594 12322803))) (.lf 20483318 20483318)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10112396 10112396) (.lf 12065092 12285633)) (.spT (.lf 10079645 10079645) (.lf 12035693 12256234))) (.lf 20422856 20422856)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10047192 10047192) (.lf 12006340 12221370)) (.spT (.lf 10015031 10015031) (.lf 11977057 12192087))) (.lf 20363604 20363604)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9983158 9983158) (.lf 11942030 12155320)) (.spT (.lf 9951571 9951571) (.lf 11912861 12131984))) (.lf 20305531 20305531)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9920264 9920264) (.lf 11879476 12095421)) (.spT (.lf 9889235 9889235) (.lf 11856341 12060719))) (.lf 20248605 20248605)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9858480 9858480) (.lf 11821660 12032133)) (.spT (.spC (.lf 9765946 9936117) (.lf 9820415 9820415)) (.lf 11792840 12009077))) (.lf 20192793 20192793)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 9737381 9903547) (.lf 9790262 9790262)) (.lf 11758347 11970444)) (.spT (.spC (.lf 9672521 9838777) (.lf 9672521 9838777)) (.lf 11735381 11947478))) (.lf 20138068 20138068)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208244282644131237209544065024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 9648941 9815613) (.spT (.lf 8694708 8694708) (.lf 9648941 9815613))) (.lf 11706772 11919174)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208244282644131237209544065024, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8679845 8679845) (.lf 9630040 9796847)) (.spT (.lf 8665045 8665045) (.lf 9615948 9782754))) (.lf 11672442 11884843)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_6_p9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20084399 20084399) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10178803 10178803) (.lf 12132184 12358312)) (.spT (.lf 10145447 10145447) (.lf 12102594 12322803))) (.lf 20483318 20483318)) (.spT (.spC (.spT (.lf 10112396 10112396) (.lf 12065092 12285633)) (.spT (.lf 10079645 10079645) (.lf 12035693 12256234))) (.lf 20422856 20422856))) (.spC (.spT (.spC (.spT (.lf 10047192 10047192) (.lf 12006340 12221370)) (.spT (.lf 10015031 10015031) (.lf 11977057 12192087))) (.lf 20363604 20363604)) (.spT (.spC (.spT (.lf 9983158 9983158) (.lf 11942030 12155320)) (.spT (.lf 9951571 9951571) (.lf 11912861 12131984))) (.lf 20305531 20305531)))) (.spC (.spC (.spT (.spC (.spT (.lf 9920264 9920264) (.lf 11879476 12095421)) (.spT (.lf 9889235 9889235) (.lf 11856341 12060719))) (.lf 20248605 20248605)) (.spT (.spC (.spT (.lf 9858480 9858480) (.lf 11821660 12032133)) (.spT (.spC (.lf 9765946 9936117) (.lf 9820415 9820415)) (.lf 11792840 12009077))) (.lf 20192793 20192793))) (.spC (.spT (.spC (.spT (.spC (.lf 9737381 9903547) (.lf 9790262 9790262)) (.lf 11758347 11970444)) (.spT (.spC (.lf 9672521 9838777) (.lf 9672521 9838777)) (.lf 11735381 11947478))) (.lf 20138068 20138068)) (.spT (.spC (.spT (.spC (.lf 9648941 9815613) (.spT (.lf 8694708 8694708) (.lf 9648941 9815613))) (.lf 11706772 11919174)) (.spT (.spC (.spT (.lf 8679845 8679845) (.lf 9630040 9796847)) (.spT (.lf 8665045 8665045) (.lf 9615948 9782754))) (.lf 11672442 11884843))) (.lf 20084399 20084399))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B0b_sub_6_p0 c4_B0b_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B0b_sub_6_p2 c4_B0b_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B0b_sub_6_p4 c4_B0b_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B0b_sub_6_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208244282644131237209544065024, 0, true⟩) (by decide +kernel) c4_B0b_sub_6_p7 c4_B0b_sub_6_p8) c4_B0b_sub_6_p9))))

private theorem c4_B0b_sub_7_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208249118347409695726242889728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8650309 8650309) (.lf 9603134 9768275)) (.spT (.lf 8635634 8635634) (.lf 9593756 9754208))) (.lf 11651196 11857160)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208249118347409695726242889728, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8621022 8621022) (.lf 9575082 9740342)) (.spT (.lf 8606472 8606472) (.lf 9565732 9726316))) (.lf 11617162 11823126)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 20031760 20031760) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8591983 8591983) (.lf 9547058 9711713)) (.spT (.lf 8577555 8577555) (.lf 9533066 9697721))) (.lf 11588819 11798743)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8563188 8563188) (.lf 9519120 9683863)) (.spT (.lf 8548880 8548880) (.lf 9505155 9669899))) (.lf 11566206 11776131)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 19980123 19980123) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8534633 8534633) (.lf 9491980 9652432)) (.spT (.lf 8520445 8520445) (.lf 9478082 9638534))) (.lf 11538056 11743579)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8506316 8506316) (.lf 9464776 9625316)) (.spT (.lf 8492246 8492246) (.lf 9450938 9611479))) (.lf 11515521 11721044)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 19779525 20134389) (.lf 19779525 20134389)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8478235 8478235) (.lf 9433063 9596811)) (.spT (.lf 8464281 8464281) (.lf 9423860 9583007))) (.lf 11488134 11687555)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p10 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8450385 8450385) (.lf 9405535 9570387)) (.spT (.lf 8436546 8436546) (.lf 9396359 9556622))) (.lf 11454609 11659617)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_7_p11 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 19721662 20076347) (.lf 19721662 20076347)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8650309 8650309) (.lf 9603134 9768275)) (.spT (.lf 8635634 8635634) (.lf 9593756 9754208))) (.lf 11651196 11857160)) (.spT (.spC (.spT (.lf 8621022 8621022) (.lf 9575082 9740342)) (.spT (.lf 8606472 8606472) (.lf 9565732 9726316))) (.lf 11617162 11823126))) (.lf 20031760 20031760)) (.spT (.spC (.spT (.spC (.spT (.lf 8591983 8591983) (.lf 9547058 9711713)) (.spT (.lf 8577555 8577555) (.lf 9533066 9697721))) (.lf 11588819 11798743)) (.spT (.spC (.spT (.lf 8563188 8563188) (.lf 9519120 9683863)) (.spT (.lf 8548880 8548880) (.lf 9505155 9669899))) (.lf 11566206 11776131))) (.lf 19980123 19980123))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8534633 8534633) (.lf 9491980 9652432)) (.spT (.lf 8520445 8520445) (.lf 9478082 9638534))) (.lf 11538056 11743579)) (.spT (.spC (.spT (.lf 8506316 8506316) (.lf 9464776 9625316)) (.spT (.lf 8492246 8492246) (.lf 9450938 9611479))) (.lf 11515521 11721044))) (.spC (.lf 19779525 20134389) (.lf 19779525 20134389))) (.spT (.spC (.spT (.spC (.spT (.lf 8478235 8478235) (.lf 9433063 9596811)) (.spT (.lf 8464281 8464281) (.lf 9423860 9583007))) (.lf 11488134 11687555)) (.spT (.spC (.spT (.lf 8450385 8450385) (.lf 9405535 9570387)) (.spT (.lf 8436546 8436546) (.lf 9396359 9556622))) (.lf 11454609 11659617))) (.spC (.lf 19721662 20076347) (.lf 19721662 20076347))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208249118347409695726242889728, 0, true⟩) (by decide +kernel) c4_B0b_sub_7_p0 c4_B0b_sub_7_p1) c4_B0b_sub_7_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208253954050688154242941714432, 0, true⟩) (by decide +kernel) c4_B0b_sub_7_p3 c4_B0b_sub_7_p4) c4_B0b_sub_7_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208258789753966612759640539136, 0, true⟩) (by decide +kernel) c4_B0b_sub_7_p6 c4_B0b_sub_7_p7) c4_B0b_sub_7_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208263625457245071276339363840, 0, true⟩) (by decide +kernel) c4_B0b_sub_7_p9 c4_B0b_sub_7_p10) c4_B0b_sub_7_p11)))

private theorem c4_B0b_sub_8_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8422764 8422764) (.lf 9382501 9542170)) (.spT (.lf 8409038 8409038) (.lf 9368758 9528426))) (.lf 11437716 11637482)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8395369 8395369) (.lf 9355094 9514879)) (.spT (.lf 8381756 8381756) (.lf 9345958 9501176))) (.lf 11404305 11604071)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 19654228 20069388) (.lf 19615841 20011807)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8368198 8368198) (.lf 9327731 9487467)) (.spT (.lf 8354695 8354695) (.lf 9318613 9473790))) (.lf 11382064 11577143)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8341247 8341247) (.lf 9305522 9460766)) (.spT (.lf 8327854 8327854) (.lf 9287365 9447148))) (.lf 13533055 13533055)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17716158 17716158) (.lf 19596759 19992427)) (.spT (.lf 17691864 17691864) (.lf 19577622 19973290))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8314515 8314515) (.lf 9278304 9435054)) (.spT (.lf 8301229 8301229) (.lf 9264726 9421476))) (.lf 13507823 13507823)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8287998 8287998) (.lf 9247094 9406960)) (.spT (.lf 8274819 8274819) (.lf 9238082 9393441))) (.lf 13482806 13482806)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17667789 17667789) (.lf 19558484 19944224)) (.spT (.lf 17643929 17643929) (.lf 19539421 19915629))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8261693 8261693) (.lf 9224844 9382601)) (.spT (.lf 8248620 8248620) (.lf 9211351 9369107))) (.lf 13458002 13458002)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p10 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8235599 8235599) (.lf 9197923 9353748)) (.spT (.lf 8222630 8222630) (.lf 9184463 9340288))) (.lf 13433408 13433408)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_8_p11 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17620284 17620284) (.lf 19510781 19898281)) (.spT (.lf 17596848 17596848) (.lf 19482256 19869756))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8422764 8422764) (.lf 9382501 9542170)) (.spT (.lf 8409038 8409038) (.lf 9368758 9528426))) (.lf 11437716 11637482)) (.spT (.spC (.spT (.lf 8395369 8395369) (.lf 9355094 9514879)) (.spT (.lf 8381756 8381756) (.lf 9345958 9501176))) (.lf 11404305 11604071))) (.spC (.lf 19654228 20069388) (.lf 19615841 20011807))) (.spT (.spC (.spT (.spC (.spT (.lf 8368198 8368198) (.lf 9327731 9487467)) (.spT (.lf 8354695 8354695) (.lf 9318613 9473790))) (.lf 11382064 11577143)) (.spT (.spC (.spT (.lf 8341247 8341247) (.lf 9305522 9460766)) (.spT (.lf 8327854 8327854) (.lf 9287365 9447148))) (.lf 13533055 13533055))) (.spC (.spT (.lf 17716158 17716158) (.lf 19596759 19992427)) (.spT (.lf 17691864 17691864) (.lf 19577622 19973290))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8314515 8314515) (.lf 9278304 9435054)) (.spT (.lf 8301229 8301229) (.lf 9264726 9421476))) (.lf 13507823 13507823)) (.spT (.spC (.spT (.lf 8287998 8287998) (.lf 9247094 9406960)) (.spT (.lf 8274819 8274819) (.lf 9238082 9393441))) (.lf 13482806 13482806))) (.spC (.spT (.lf 17667789 17667789) (.lf 19558484 19944224)) (.spT (.lf 17643929 17643929) (.lf 19539421 19915629)))) (.spT (.spC (.spT (.spC (.spT (.lf 8261693 8261693) (.lf 9224844 9382601)) (.spT (.lf 8248620 8248620) (.lf 9211351 9369107))) (.lf 13458002 13458002)) (.spT (.spC (.spT (.lf 8235599 8235599) (.lf 9197923 9353748)) (.spT (.lf 8222630 8222630) (.lf 9184463 9340288))) (.lf 13433408 13433408))) (.spC (.spT (.lf 17620284 17620284) (.lf 19510781 19898281)) (.spT (.lf 17596848 17596848) (.lf 19482256 19869756)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208268461160523529793038188544, 0, true⟩) (by decide +kernel) c4_B0b_sub_8_p0 c4_B0b_sub_8_p1) c4_B0b_sub_8_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208273296863801988309737013248, 0, true⟩) (by decide +kernel) c4_B0b_sub_8_p3 c4_B0b_sub_8_p4) c4_B0b_sub_8_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208278132567080446826435837952, 0, true⟩) (by decide +kernel) c4_B0b_sub_8_p6 c4_B0b_sub_8_p7) c4_B0b_sub_8_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208282968270358905343134662656, 0, true⟩) (by decide +kernel) c4_B0b_sub_8_p9 c4_B0b_sub_8_p10) c4_B0b_sub_8_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11436820 11436820) (.lf 13351742 13607655)) (.spT (.lf 11390946 11390946) (.lf 13312740 13562152))) (.lf 21648156 21648156)) (.spT (.spC (.spT (.lf 11345563 11345563) (.lf 13273738 13517274)) (.spT (.lf 11300664 11300664) (.lf 13228501 13472038))) (.lf 21562568 21562568))) (.spC (.spT (.spC (.spT (.lf 11256240 11256240) (.lf 13175291 13428644)) (.spT (.lf 11212285 11212285) (.lf 13136767 13383699))) (.lf 21478943 21478943)) (.spT (.spC (.spT (.lf 11168791 11168791) (.lf 13096696 13339348)) (.spT (.lf 11125751 11125751) (.lf 13058476 13294758))) (.lf 21397216 21397216)))) (.spC (.spC (.spT (.spC (.spT (.lf 11083157 11083157) (.lf 13014496 13251104)) (.spT (.lf 11041003 11041003) (.lf 12976442 13213050))) (.lf 21317328 21317328)) (.spT (.spC (.spT (.lf 10999281 10999281) (.lf 12932200 13170467)) (.spT (.lf 10957987 10957987) (.lf 12888019 13126286))) (.lf 21239221 21239221))) (.spC (.spT (.spC (.spT (.lf 10917111 10917111) (.lf 12850310 13084699)) (.spT (.lf 10876650 10876650) (.lf 12812626 13047014))) (.lf 21162841 21162841)) (.spT (.spC (.spT (.lf 10836595 10836595) (.lf 12771914 13010537)) (.spT (.lf 10796941 10796941) (.lf 12734569 12966968))) (.lf 21088134 21088134))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10757683 10757683) (.lf 12697173 12932562)) (.spT (.lf 10718813 10718813) (.lf 12660010 12889205))) (.lf 21015050 21015050)) (.spT (.spC (.spT (.lf 10680327 10680327) (.lf 12621203 12855016)) (.spT (.lf 10642219 10642219) (.lf 12584299 12818112))) (.lf 20943539 20943539))) (.spC (.spT (.spC (.spT (.lf 10604482 10604482) (.lf 12551787 12779829)) (.spT (.lf 10567113 10567113) (.lf 12509011 12737053))) (.lf 20873556 20873556)) (.spT (.spC (.spT (.lf 10530105 10530105) (.lf 12472426 12700894)) (.spT (.lf 10493453 10493453) (.lf 12435921 12664390))) (.lf 20805054 20805054)))) (.spC (.spC (.spT (.spC (.spT (.lf 10457152 10457152) (.lf 12405675 12632794)) (.spT (.lf 10421198 10421198) (.lf 12369330 12590391))) (.lf 20737991 20737991)) (.spT (.spC (.spT (.lf 10385584 10385584) (.lf 12331305 12556601)) (.spT (.lf 10350307 10350307) (.lf 12295178 12520474))) (.lf 20672325 20672325))) (.spC (.spT (.spC (.spT (.lf 10315361 10315361) (.lf 12269335 12490994)) (.spT (.lf 10280743 10280743) (.lf 12233460 12455119))) (.lf 20608017 20608017)) (.spT (.spC (.spT (.lf 10246446 10246446) (.lf 12197678 12417709)) (.spT (.lf 10212468 10212468) (.lf 12161943 12387929))) (.lf 20545027 20545027)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10178803 10178803) (.lf 12132184 12358312)) (.spT (.lf 10145447 10145447) (.lf 12102594 12322803))) (.lf 20483318 20483318)) (.spT (.spC (.spT (.lf 10112396 10112396) (.lf 12065092 12285633)) (.spT (.lf 10079645 10079645) (.lf 12035693 12256234))) (.lf 20422856 20422856))) (.spC (.spT (.spC (.spT (.lf 10047192 10047192) (.lf 12006340 12221370)) (.spT (.lf 10015031 10015031) (.lf 11977057 12192087))) (.lf 20363604 20363604)) (.spT (.spC (.spT (.lf 9983158 9983158) (.lf 11942030 12155320)) (.spT (.lf 9951571 9951571) (.lf 11912861 12131984))) (.lf 20305531 20305531)))) (.spC (.spC (.spT (.spC (.spT (.lf 9920264 9920264) (.lf 11879476 12095421)) (.spT (.lf 9889235 9889235) (.lf 11856341 12060719))) (.lf 20248605 20248605)) (.spT (.spC (.spT (.lf 9858480 9858480) (.lf 11821660 12032133)) (.spT (.spC (.lf 9765946 9936117) (.lf 9820415 9820415)) (.lf 11792840 12009077))) (.lf 20192793 20192793))) (.spC (.spT (.spC (.spT (.spC (.lf 9737381 9903547) (.lf 9790262 9790262)) (.lf 11758347 11970444)) (.spT (.spC (.lf 9672521 9838777) (.lf 9672521 9838777)) (.lf 11735381 11947478))) (.lf 20138068 20138068)) (.spT (.spC (.spT (.spC (.lf 9648941 9815613) (.spT (.lf 8694708 8694708) (.lf 9648941 9815613))) (.lf 11706772 11919174)) (.spT (.spC (.spT (.lf 8679845 8679845) (.lf 9630040 9796847)) (.spT (.lf 8665045 8665045) (.lf 9615948 9782754))) (.lf 11672442 11884843))) (.lf 20084399 20084399))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8650309 8650309) (.lf 9603134 9768275)) (.spT (.lf 8635634 8635634) (.lf 9593756 9754208))) (.lf 11651196 11857160)) (.spT (.spC (.spT (.lf 8621022 8621022) (.lf 9575082 9740342)) (.spT (.lf 8606472 8606472) (.lf 9565732 9726316))) (.lf 11617162 11823126))) (.lf 20031760 20031760)) (.spT (.spC (.spT (.spC (.spT (.lf 8591983 8591983) (.lf 9547058 9711713)) (.spT (.lf 8577555 8577555) (.lf 9533066 9697721))) (.lf 11588819 11798743)) (.spT (.spC (.spT (.lf 8563188 8563188) (.lf 9519120 9683863)) (.spT (.lf 8548880 8548880) (.lf 9505155 9669899))) (.lf 11566206 11776131))) (.lf 19980123 19980123))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8534633 8534633) (.lf 9491980 9652432)) (.spT (.lf 8520445 8520445) (.lf 9478082 9638534))) (.lf 11538056 11743579)) (.spT (.spC (.spT (.lf 8506316 8506316) (.lf 9464776 9625316)) (.spT (.lf 8492246 8492246) (.lf 9450938 9611479))) (.lf 11515521 11721044))) (.spC (.lf 19779525 20134389) (.lf 19779525 20134389))) (.spT (.spC (.spT (.spC (.spT (.lf 8478235 8478235) (.lf 9433063 9596811)) (.spT (.lf 8464281 8464281) (.lf 9423860 9583007))) (.lf 11488134 11687555)) (.spT (.spC (.spT (.lf 8450385 8450385) (.lf 9405535 9570387)) (.spT (.lf 8436546 8436546) (.lf 9396359 9556622))) (.lf 11454609 11659617))) (.spC (.lf 19721662 20076347) (.lf 19721662 20076347))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8422764 8422764) (.lf 9382501 9542170)) (.spT (.lf 8409038 8409038) (.lf 9368758 9528426))) (.lf 11437716 11637482)) (.spT (.spC (.spT (.lf 8395369 8395369) (.lf 9355094 9514879)) (.spT (.lf 8381756 8381756) (.lf 9345958 9501176))) (.lf 11404305 11604071))) (.spC (.lf 19654228 20069388) (.lf 19615841 20011807))) (.spT (.spC (.spT (.spC (.spT (.lf 8368198 8368198) (.lf 9327731 9487467)) (.spT (.lf 8354695 8354695) (.lf 9318613 9473790))) (.lf 11382064 11577143)) (.spT (.spC (.spT (.lf 8341247 8341247) (.lf 9305522 9460766)) (.spT (.lf 8327854 8327854) (.lf 9287365 9447148))) (.lf 13533055 13533055))) (.spC (.spT (.lf 17716158 17716158) (.lf 19596759 19992427)) (.spT (.lf 17691864 17691864) (.lf 19577622 19973290))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8314515 8314515) (.lf 9278304 9435054)) (.spT (.lf 8301229 8301229) (.lf 9264726 9421476))) (.lf 13507823 13507823)) (.spT (.spC (.spT (.lf 8287998 8287998) (.lf 9247094 9406960)) (.spT (.lf 8274819 8274819) (.lf 9238082 9393441))) (.lf 13482806 13482806))) (.spC (.spT (.lf 17667789 17667789) (.lf 19558484 19944224)) (.spT (.lf 17643929 17643929) (.lf 19539421 19915629)))) (.spT (.spC (.spT (.spC (.spT (.lf 8261693 8261693) (.lf 9224844 9382601)) (.spT (.lf 8248620 8248620) (.lf 9211351 9369107))) (.lf 13458002 13458002)) (.spT (.spC (.spT (.lf 8235599 8235599) (.lf 9197923 9353748)) (.spT (.lf 8222630 8222630) (.lf 9184463 9340288))) (.lf 13433408 13433408))) (.spC (.spT (.lf 17620284 17620284) (.lf 19510781 19898281)) (.spT (.lf 17596848 17596848) (.lf 19482256 19869756)))))) = true) :=
  ⟨c4_B0b_sub_5, c4_B0b_sub_6, c4_B0b_sub_7, c4_B0b_sub_8⟩
