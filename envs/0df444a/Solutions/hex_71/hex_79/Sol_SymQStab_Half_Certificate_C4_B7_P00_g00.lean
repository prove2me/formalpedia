-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:12.306194+00:00
-- url     : https://prove2.me/submissions/4daa7f70-9683-4904-9840-f3e8a87e094d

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

theorem c4_B7_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_1_p0 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 13511462 26362626) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p1 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 12948416 25285396) (.spC (.lf 12695517 24779598) (.spC (.lf 12596333 24568833) (.spC (.spT (.lf 14075803 14075803) (.lf 12571551 24519328)) (.spT (.lf 13991848 13991848) (.lf 12510346 24409159)))))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p2 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13909385 13909385) (.lf 12449715 24300792)) (.spT (.lf 13828376 13828376) (.lf 12401178 24191584))) (.spC (.spT (.lf 13748781 13748781) (.lf 12352830 24094841)) (.spT (.lf 13670565 13670565) (.lf 12292631 23986482)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p3 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13593692 13593692) (.lf 12244831 23890778)) (.spT (.lf 13518127 13518127) (.lf 12197093 23783367))) (.spC (.spT (.lf 13443837 13443837) (.lf 12149459 23688262)) (.spT (.lf 13370791 13370791) (.lf 12096224 23593622)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p4 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13298957 13298957) (.lf 12043386 23499951)) (.spT (.lf 13228305 13228305) (.lf 12002302 23411914))) (.spC (.spT (.lf 13158807 13158807) (.lf 11949663 23312551)) (.spT (.lf 13090435 13090435) (.lf 11908899 23231023)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p5 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13023161 13023161) (.lf 11862553 23138307)) (.spT (.lf 12956959 12956959) (.lf 11822066 23051550))) (.spC (.spT (.lf 12891803 12891803) (.lf 11775976 22965176)) (.spT (.lf 8618481 16833559) (.lf 11735804 22884833)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p6 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 26060976 50980595) (.spC (.lf 25042969 48944581) (.spC (.lf 24602760 48161988) (.spC (.lf 24434577 47801596) (.lf 24434577 47801596))))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p7 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 44834481 88063050) (.spC (.lf 43783673 86136568) (.spC (.lf 43441613 85281418) (.spC (.lf 43229496 84899607) (.lf 43229496 84899607))))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p8 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 82216480 162865783) (.spC (.lf 81253005 160938834) (.spC (.lf 80776913 159986650) (.lf 80776913 159986650)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p9 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 156205141 314485331) (.spC (.lf 155289876 312654802) (.lf 155289876 312654802))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p10 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 301212218 625854556) (.lf 301212218 625854556)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p11 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 577564162 1270908342) (.lf 577564162 1270908342)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_1_p12 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1071266289 2569268405) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_1 :
    evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 13511462 26362626) (.spC (.spC (.lf 12948416 25285396) (.spC (.lf 12695517 24779598) (.spC (.lf 12596333 24568833) (.spC (.spT (.lf 14075803 14075803) (.lf 12571551 24519328)) (.spT (.lf 13991848 13991848) (.lf 12510346 24409159)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13909385 13909385) (.lf 12449715 24300792)) (.spT (.lf 13828376 13828376) (.lf 12401178 24191584))) (.spC (.spT (.lf 13748781 13748781) (.lf 12352830 24094841)) (.spT (.lf 13670565 13670565) (.lf 12292631 23986482)))) (.spC (.spC (.spT (.lf 13593692 13593692) (.lf 12244831 23890778)) (.spT (.lf 13518127 13518127) (.lf 12197093 23783367))) (.spC (.spT (.lf 13443837 13443837) (.lf 12149459 23688262)) (.spT (.lf 13370791 13370791) (.lf 12096224 23593622))))) (.spC (.spC (.spC (.spT (.lf 13298957 13298957) (.lf 12043386 23499951)) (.spT (.lf 13228305 13228305) (.lf 12002302 23411914))) (.spC (.spT (.lf 13158807 13158807) (.lf 11949663 23312551)) (.spT (.lf 13090435 13090435) (.lf 11908899 23231023)))) (.spC (.spC (.spT (.lf 13023161 13023161) (.lf 11862553 23138307)) (.spT (.lf 12956959 12956959) (.lf 11822066 23051550))) (.spC (.spT (.lf 12891803 12891803) (.lf 11775976 22965176)) (.spT (.lf 8618481 16833559) (.lf 11735804 22884833)))))))) (.spC (.lf 26060976 50980595) (.spC (.lf 25042969 48944581) (.spC (.lf 24602760 48161988) (.spC (.lf 24434577 47801596) (.lf 24434577 47801596)))))) (.spC (.lf 44834481 88063050) (.spC (.lf 43783673 86136568) (.spC (.lf 43441613 85281418) (.spC (.lf 43229496 84899607) (.lf 43229496 84899607)))))) (.spC (.lf 82216480 162865783) (.spC (.lf 81253005 160938834) (.spC (.lf 80776913 159986650) (.lf 80776913 159986650))))) (.spC (.lf 156205141 314485331) (.spC (.lf 155289876 312654802) (.lf 155289876 312654802)))) (.spC (.lf 301212218 625854556) (.lf 301212218 625854556))) (.spC (.lf 577564162 1270908342) (.lf 577564162 1270908342))) (.lf 1071266289 2569268405)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B7_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B7_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B7_sub_1_p2 c4_B7_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B7_sub_1_p4 c4_B7_sub_1_p5)))) c4_B7_sub_1_p6) c4_B7_sub_1_p7) c4_B7_sub_1_p8) c4_B7_sub_1_p9) c4_B7_sub_1_p10) c4_B7_sub_1_p11) c4_B7_sub_1_p12)

theorem c4_B7_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B7_sub_3_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13960177 27105793) (.lf 17018121 33221680)) (.spT (.lf 13719618 26690376) (.lf 16885684 32890588))) (.spC (.spT (.lf 13585634 26421760) (.lf 16720780 32561421)) (.spT (.lf 13480114 26144771) (.lf 16590910 32236746)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13299162 25828979) (.lf 16447273 31932459)) (.spT (.lf 13182843 25514986) (.lf 16303419 31628768))) (.spC (.spT (.lf 13017060 25214147) (.lf 16176541 31343539)) (.spT (.lf 12915760 24978599) (.lf 16050653 31060292)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p2 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12828515 24694621) (.lf 15942232 30797507)) (.spT (.lf 12728682 24478478) (.lf 15818168 30533871))) (.spC (.spT (.lf 12574566 24199803) (.lf 15702872 30272398)) (.spT (.lf 12427978 23935731) (.lf 15595894 30027877)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p3 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12337367 23738154) (.lf 15482186 29785883)) (.spT (.lf 12253276 23425580) (.lf 15376660 29552218))) (.spC (.spT (.lf 12169999 23354941) (.lf 15272156 29320627)) (.spT (.lf 12098899 22929501) (.lf 15182932 29097567)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p4 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11897948 22764666) (.lf 15078588 28890342)) (.spT (.lf 11828437 22580221) (.lf 14990495 28670109))) (.spC (.spT (.lf 11747881 22417513) (.lf 14888404 28465927)) (.spT (.lf 11574881 22142596) (.lf 14815848 28277283)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p5 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11506720 21975540) (.lf 14728601 28074102)) (.spT (.lf 11439494 21824732) (.lf 14642553 27887664))) (.spC (.spT (.lf 11372661 21560992) (.lf 14557006 27702228)) (.spT (.lf 11306219 21412604) (.lf 14471960 27517962)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p6 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11240450 21278815) (.lf 14387776 27348658)) (.spT (.lf 11196627 21134201) (.lf 14331683 27180380))) (.spC (.spT (.lf 11120290 21007881) (.lf 14233971 27012838)) (.spT (.lf 11076936 20864813) (.lf 14178478 26846358)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_3_p7 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10803004 20522447) (.lf 14110046 26695592)) (.spT (.lf 10750409 20387632) (.lf 14041351 26530723))) (.spC (.spT (.lf 10687500 20272825) (.lf 13959184 26379967)) (.spT (.lf 10645833 20146974) (.lf 13904762 26230308)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_3 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13960177 27105793) (.lf 17018121 33221680)) (.spT (.lf 13719618 26690376) (.lf 16885684 32890588))) (.spC (.spT (.lf 13585634 26421760) (.lf 16720780 32561421)) (.spT (.lf 13480114 26144771) (.lf 16590910 32236746)))) (.spC (.spC (.spT (.lf 13299162 25828979) (.lf 16447273 31932459)) (.spT (.lf 13182843 25514986) (.lf 16303419 31628768))) (.spC (.spT (.lf 13017060 25214147) (.lf 16176541 31343539)) (.spT (.lf 12915760 24978599) (.lf 16050653 31060292))))) (.spC (.spC (.spC (.spT (.lf 12828515 24694621) (.lf 15942232 30797507)) (.spT (.lf 12728682 24478478) (.lf 15818168 30533871))) (.spC (.spT (.lf 12574566 24199803) (.lf 15702872 30272398)) (.spT (.lf 12427978 23935731) (.lf 15595894 30027877)))) (.spC (.spC (.spT (.lf 12337367 23738154) (.lf 15482186 29785883)) (.spT (.lf 12253276 23425580) (.lf 15376660 29552218))) (.spC (.spT (.lf 12169999 23354941) (.lf 15272156 29320627)) (.spT (.lf 12098899 22929501) (.lf 15182932 29097567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11897948 22764666) (.lf 15078588 28890342)) (.spT (.lf 11828437 22580221) (.lf 14990495 28670109))) (.spC (.spT (.lf 11747881 22417513) (.lf 14888404 28465927)) (.spT (.lf 11574881 22142596) (.lf 14815848 28277283)))) (.spC (.spC (.spT (.lf 11506720 21975540) (.lf 14728601 28074102)) (.spT (.lf 11439494 21824732) (.lf 14642553 27887664))) (.spC (.spT (.lf 11372661 21560992) (.lf 14557006 27702228)) (.spT (.lf 11306219 21412604) (.lf 14471960 27517962))))) (.spC (.spC (.spC (.spT (.lf 11240450 21278815) (.lf 14387776 27348658)) (.spT (.lf 11196627 21134201) (.lf 14331683 27180380))) (.spC (.spT (.lf 11120290 21007881) (.lf 14233971 27012838)) (.spT (.lf 11076936 20864813) (.lf 14178478 26846358)))) (.spC (.spC (.spT (.lf 10803004 20522447) (.lf 14110046 26695592)) (.spT (.lf 10750409 20387632) (.lf 14041351 26530723))) (.spC (.spT (.lf 10687500 20272825) (.lf 13959184 26379967)) (.spT (.lf 10645833 20146974) (.lf 13904762 26230308))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B7_sub_3_p0 c4_B7_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B7_sub_3_p2 c4_B7_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B7_sub_3_p4 c4_B7_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B7_sub_3_p6 c4_B7_sub_3_p7)))

private theorem c4_B7_sub_4_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10598741 20034236) (.lf 13843253 26090660)) (.spT (.lf 10547090 19915334) (.lf 13775791 25942243))) (.spC (.spT (.lf 10495640 19810203) (.lf 13708591 25807712)) (.spT (.lf 10454722 19579931) (.lf 13655146 25660739)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_4_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10414354 19471442) (.lf 13602421 25528770)) (.spT (.lf 10363602 19275890) (.lf 13536133 25409451))) (.spC (.spT (.lf 10313244 19174018) (.lf 13470359 25277774)) (.spT (.lf 10283088 19073704) (.lf 13430972 25159613)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_4_p2 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10138641 18967371) (.lf 13378825 25029651)) (.spT (.lf 10094217 18876690) (.lf 13320203 24912408))) (.spC (.spT (.lf 10049946 18682716) (.lf 13261784 24795569)) (.spT (.lf 9912408 18587237) (.lf 13216544 24679238)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_4_p3 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 9873700 18501357) (.lf 13164933 24569568)) (.spT (.lf 9840018 18361741) (.lf 13120024 24460502))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_4_p4 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 9801629 18270420) (.lf 13068839 24345388)) (.spT (.spC (.lf 9768193 18138367) (.lf 9768193 18138367)) (.lf 13024257 24243487))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_4 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10598741 20034236) (.lf 13843253 26090660)) (.spT (.lf 10547090 19915334) (.lf 13775791 25942243))) (.spC (.spT (.lf 10495640 19810203) (.lf 13708591 25807712)) (.spT (.lf 10454722 19579931) (.lf 13655146 25660739)))) (.spC (.spC (.spT (.lf 10414354 19471442) (.lf 13602421 25528770)) (.spT (.lf 10363602 19275890) (.lf 13536133 25409451))) (.spC (.spT (.lf 10313244 19174018) (.lf 13470359 25277774)) (.spT (.lf 10283088 19073704) (.lf 13430972 25159613))))) (.spC (.spC (.spC (.spT (.lf 10138641 18967371) (.lf 13378825 25029651)) (.spT (.lf 10094217 18876690) (.lf 13320203 24912408))) (.spC (.spT (.lf 10049946 18682716) (.lf 13261784 24795569)) (.spT (.lf 9912408 18587237) (.lf 13216544 24679238)))) (.spC (.spC (.spT (.lf 9873700 18501357) (.lf 13164933 24569568)) (.spT (.lf 9840018 18361741) (.lf 13120024 24460502))) (.spC (.spT (.lf 9801629 18270420) (.lf 13068839 24345388)) (.spT (.spC (.lf 9768193 18138367) (.lf 9768193 18138367)) (.lf 13024257 24243487)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B7_sub_4_p0 c4_B7_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B7_sub_4_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) c4_B7_sub_4_p3 c4_B7_sub_4_p4)))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B7_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 13511462 26362626) (.spC (.spC (.lf 12948416 25285396) (.spC (.lf 12695517 24779598) (.spC (.lf 12596333 24568833) (.spC (.spT (.lf 14075803 14075803) (.lf 12571551 24519328)) (.spT (.lf 13991848 13991848) (.lf 12510346 24409159)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13909385 13909385) (.lf 12449715 24300792)) (.spT (.lf 13828376 13828376) (.lf 12401178 24191584))) (.spC (.spT (.lf 13748781 13748781) (.lf 12352830 24094841)) (.spT (.lf 13670565 13670565) (.lf 12292631 23986482)))) (.spC (.spC (.spT (.lf 13593692 13593692) (.lf 12244831 23890778)) (.spT (.lf 13518127 13518127) (.lf 12197093 23783367))) (.spC (.spT (.lf 13443837 13443837) (.lf 12149459 23688262)) (.spT (.lf 13370791 13370791) (.lf 12096224 23593622))))) (.spC (.spC (.spC (.spT (.lf 13298957 13298957) (.lf 12043386 23499951)) (.spT (.lf 13228305 13228305) (.lf 12002302 23411914))) (.spC (.spT (.lf 13158807 13158807) (.lf 11949663 23312551)) (.spT (.lf 13090435 13090435) (.lf 11908899 23231023)))) (.spC (.spC (.spT (.lf 13023161 13023161) (.lf 11862553 23138307)) (.spT (.lf 12956959 12956959) (.lf 11822066 23051550))) (.spC (.spT (.lf 12891803 12891803) (.lf 11775976 22965176)) (.spT (.lf 8618481 16833559) (.lf 11735804 22884833)))))))) (.spC (.lf 26060976 50980595) (.spC (.lf 25042969 48944581) (.spC (.lf 24602760 48161988) (.spC (.lf 24434577 47801596) (.lf 24434577 47801596)))))) (.spC (.lf 44834481 88063050) (.spC (.lf 43783673 86136568) (.spC (.lf 43441613 85281418) (.spC (.lf 43229496 84899607) (.lf 43229496 84899607)))))) (.spC (.lf 82216480 162865783) (.spC (.lf 81253005 160938834) (.spC (.lf 80776913 159986650) (.lf 80776913 159986650))))) (.spC (.lf 156205141 314485331) (.spC (.lf 155289876 312654802) (.lf 155289876 312654802)))) (.spC (.lf 301212218 625854556) (.lf 301212218 625854556))) (.spC (.lf 577564162 1270908342) (.lf 577564162 1270908342))) (.lf 1071266289 2569268405)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13960177 27105793) (.lf 17018121 33221680)) (.spT (.lf 13719618 26690376) (.lf 16885684 32890588))) (.spC (.spT (.lf 13585634 26421760) (.lf 16720780 32561421)) (.spT (.lf 13480114 26144771) (.lf 16590910 32236746)))) (.spC (.spC (.spT (.lf 13299162 25828979) (.lf 16447273 31932459)) (.spT (.lf 13182843 25514986) (.lf 16303419 31628768))) (.spC (.spT (.lf 13017060 25214147) (.lf 16176541 31343539)) (.spT (.lf 12915760 24978599) (.lf 16050653 31060292))))) (.spC (.spC (.spC (.spT (.lf 12828515 24694621) (.lf 15942232 30797507)) (.spT (.lf 12728682 24478478) (.lf 15818168 30533871))) (.spC (.spT (.lf 12574566 24199803) (.lf 15702872 30272398)) (.spT (.lf 12427978 23935731) (.lf 15595894 30027877)))) (.spC (.spC (.spT (.lf 12337367 23738154) (.lf 15482186 29785883)) (.spT (.lf 12253276 23425580) (.lf 15376660 29552218))) (.spC (.spT (.lf 12169999 23354941) (.lf 15272156 29320627)) (.spT (.lf 12098899 22929501) (.lf 15182932 29097567)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11897948 22764666) (.lf 15078588 28890342)) (.spT (.lf 11828437 22580221) (.lf 14990495 28670109))) (.spC (.spT (.lf 11747881 22417513) (.lf 14888404 28465927)) (.spT (.lf 11574881 22142596) (.lf 14815848 28277283)))) (.spC (.spC (.spT (.lf 11506720 21975540) (.lf 14728601 28074102)) (.spT (.lf 11439494 21824732) (.lf 14642553 27887664))) (.spC (.spT (.lf 11372661 21560992) (.lf 14557006 27702228)) (.spT (.lf 11306219 21412604) (.lf 14471960 27517962))))) (.spC (.spC (.spC (.spT (.lf 11240450 21278815) (.lf 14387776 27348658)) (.spT (.lf 11196627 21134201) (.lf 14331683 27180380))) (.spC (.spT (.lf 11120290 21007881) (.lf 14233971 27012838)) (.spT (.lf 11076936 20864813) (.lf 14178478 26846358)))) (.spC (.spC (.spT (.lf 10803004 20522447) (.lf 14110046 26695592)) (.spT (.lf 10750409 20387632) (.lf 14041351 26530723))) (.spC (.spT (.lf 10687500 20272825) (.lf 13959184 26379967)) (.spT (.lf 10645833 20146974) (.lf 13904762 26230308))))))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10598741 20034236) (.lf 13843253 26090660)) (.spT (.lf 10547090 19915334) (.lf 13775791 25942243))) (.spC (.spT (.lf 10495640 19810203) (.lf 13708591 25807712)) (.spT (.lf 10454722 19579931) (.lf 13655146 25660739)))) (.spC (.spC (.spT (.lf 10414354 19471442) (.lf 13602421 25528770)) (.spT (.lf 10363602 19275890) (.lf 13536133 25409451))) (.spC (.spT (.lf 10313244 19174018) (.lf 13470359 25277774)) (.spT (.lf 10283088 19073704) (.lf 13430972 25159613))))) (.spC (.spC (.spC (.spT (.lf 10138641 18967371) (.lf 13378825 25029651)) (.spT (.lf 10094217 18876690) (.lf 13320203 24912408))) (.spC (.spT (.lf 10049946 18682716) (.lf 13261784 24795569)) (.spT (.lf 9912408 18587237) (.lf 13216544 24679238)))) (.spC (.spC (.spT (.lf 9873700 18501357) (.lf 13164933 24569568)) (.spT (.lf 9840018 18361741) (.lf 13120024 24460502))) (.spC (.spT (.lf 9801629 18270420) (.lf 13068839 24345388)) (.spT (.spC (.lf 9768193 18138367) (.lf 9768193 18138367)) (.lf 13024257 24243487)))))) = true) :=
  ⟨c4_B7_bot_s0_0, c4_B7_sub_1, c4_B7_bot_s0_1, c4_B7_sub_3, c4_B7_sub_4⟩
