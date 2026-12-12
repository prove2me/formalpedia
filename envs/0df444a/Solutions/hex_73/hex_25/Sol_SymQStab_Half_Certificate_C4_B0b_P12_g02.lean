-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P12_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:44.690112+00:00
-- url     : https://prove2.me/submissions/0c8eb142-579f-4e58-85fe-d5f938128f44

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

private theorem c4_B0b_sub_197_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 415475094 427024882) (.lf 503415827 519452387)) (.spT (.lf 409096037 418908616) (.lf 494618268 508839211))) (.spC (.spT (.lf 589695147 611930454) (.lf 632964183 657672007)) (.spT (.lf 580624462 599234850) (.lf 621924110 644178584)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_197_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 401532955 411279729) (.lf 486706612 499929862)) (.spT (.lf 396553207 404162555) (.lf 480488875 491524168))) (.spC (.lf 607886769 625854967) (.spT (.lf 562937134 578535412) (.lf 605512212 622293130)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_197 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 415475094 427024882) (.lf 503415827 519452387)) (.spT (.lf 409096037 418908616) (.lf 494618268 508839211))) (.spC (.spT (.lf 589695147 611930454) (.lf 632964183 657672007)) (.spT (.lf 580624462 599234850) (.lf 621924110 644178584)))) (.spT (.spC (.spT (.lf 401532955 411279729) (.lf 486706612 499929862)) (.spT (.lf 396553207 404162555) (.lf 480488875 491524168))) (.spC (.lf 607886769 625854967) (.spT (.lf 562937134 578535412) (.lf 605512212 622293130))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B0b_sub_197_p0 c4_B0b_sub_197_p1)

theorem c4_B0b_sub_198 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 796459724 833749714) (.lf 961244495 1015699565)) (.spT (.lf 772651428 801665869) (.lf 933516288 974199683))) (.spC (.spT (.lf 1118422806 1194048081) (.lf 1275189182 1369532831)) (.spT (.lf 1090408362 1145493919) (.lf 1167968789 1232179102)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_199_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1427049682 1545354608) (.lf 1500306852 1630332926)) (.lf 1465550709 1563716984)) (.spC (.lf 1782415833 1966407998) (.lf 1748006261 1890706939))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_199_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 2046188509 2298037094) (.lf 2106135438 2373969870)) (.lf 2006686800 2195332651)) (.spC (.spT (.lf 2230105531 2530044526) (.spC (.lf 2358031803 2712496750) (.lf 2343351739 2676845166))) (.spT (.lf 2246882747 2488101486) (.lf 2305603003 2559404654)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_199 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1427049682 1545354608) (.lf 1500306852 1630332926)) (.lf 1465550709 1563716984)) (.spC (.lf 1782415833 1966407998) (.lf 1748006261 1890706939))) (.spT (.spC (.spT (.lf 2046188509 2298037094) (.lf 2106135438 2373969870)) (.lf 2006686800 2195332651)) (.spC (.spT (.lf 2230105531 2530044526) (.spC (.lf 2358031803 2712496750) (.lf 2343351739 2676845166))) (.spT (.lf 2246882747 2488101486) (.lf 2305603003 2559404654))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0b_sub_199_p0 c4_B0b_sub_199_p1)

theorem c4_B0b_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_201_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15326701 15326701) (.lf 16625718 16703538)) (.spT (.lf 15320442 15320442) (.lf 16617596 16695416))) (.lf 22023913 22023913)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15314213 15314213) (.lf 16606893 16686011)) (.spT (.lf 15308015 15308015) (.lf 16606893 16686011))) (.lf 22006008 22006008)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27384189 27384189) (.lf 29983847 30131180)) (.spT (.lf 27361926 27361926) (.lf 29954594 30116553))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15301846 15301846) (.lf 16598792 16676659)) (.spT (.lf 15295708 15295708) (.lf 16590691 16668558))) (.lf 21988277 21988277)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15289601 15289601) (.lf 16582582 16660468)) (.spT (.lf 15283523 15283523) (.lf 16574489 16652375))) (.lf 21970720 21970720)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27339880 27339880) (.lf 29925370 30089900)) (.spT (.lf 27318050 27318050) (.lf 29910758 30060676))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15277475 15277475) (.lf 16574482 16651129)) (.spT (.lf 15271457 15271457) (.lf 16566392 16643039))) (.lf 21953336 21953336)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15265469 15265469) (.lf 16558303 16637563)) (.spT (.lf 15259511 15259511) (.lf 16550222 16629482))) (.lf 21936123 21936123)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27296434 27296434) (.lf 29881541 30031406)) (.spT (.lf 27275033 27275033) (.lf 29866958 30016822))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15253582 15253582) (.lf 16550210 16622747)) (.spT (.lf 15247684 15247684) (.lf 16542137 16614674))) (.lf 21919081 21919081)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15241814 15241814) (.lf 16534060 16610776)) (.spT (.lf 15235974 15235974) (.lf 16525991 16602706))) (.lf 21902210 21902210)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_201_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27253843 27253843) (.lf 29837791 29987607)) (.spT (.lf 27232865 27232865) (.lf 29808666 29958482))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_201 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15326701 15326701) (.lf 16625718 16703538)) (.spT (.lf 15320442 15320442) (.lf 16617596 16695416))) (.lf 22023913 22023913)) (.spT (.spC (.spT (.lf 15314213 15314213) (.lf 16606893 16686011)) (.spT (.lf 15308015 15308015) (.lf 16606893 16686011))) (.lf 22006008 22006008))) (.spC (.spT (.lf 27384189 27384189) (.lf 29983847 30131180)) (.spT (.lf 27361926 27361926) (.lf 29954594 30116553)))) (.spT (.spC (.spT (.spC (.spT (.lf 15301846 15301846) (.lf 16598792 16676659)) (.spT (.lf 15295708 15295708) (.lf 16590691 16668558))) (.lf 21988277 21988277)) (.spT (.spC (.spT (.lf 15289601 15289601) (.lf 16582582 16660468)) (.spT (.lf 15283523 15283523) (.lf 16574489 16652375))) (.lf 21970720 21970720))) (.spC (.spT (.lf 27339880 27339880) (.lf 29925370 30089900)) (.spT (.lf 27318050 27318050) (.lf 29910758 30060676))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15277475 15277475) (.lf 16574482 16651129)) (.spT (.lf 15271457 15271457) (.lf 16566392 16643039))) (.lf 21953336 21953336)) (.spT (.spC (.spT (.lf 15265469 15265469) (.lf 16558303 16637563)) (.spT (.lf 15259511 15259511) (.lf 16550222 16629482))) (.lf 21936123 21936123))) (.spC (.spT (.lf 27296434 27296434) (.lf 29881541 30031406)) (.spT (.lf 27275033 27275033) (.lf 29866958 30016822)))) (.spT (.spC (.spT (.spC (.spT (.lf 15253582 15253582) (.lf 16550210 16622747)) (.spT (.lf 15247684 15247684) (.lf 16542137 16614674))) (.lf 21919081 21919081)) (.spT (.spC (.spT (.lf 15241814 15241814) (.lf 16534060 16610776)) (.spT (.lf 15235974 15235974) (.lf 16525991 16602706))) (.lf 21902210 21902210))) (.spC (.spT (.lf 27253843 27253843) (.lf 29837791 29987607)) (.spT (.lf 27232865 27232865) (.lf 29808666 29958482)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩) (by decide +kernel) c4_B0b_sub_201_p0 c4_B0b_sub_201_p1) c4_B0b_sub_201_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩) (by decide +kernel) c4_B0b_sub_201_p3 c4_B0b_sub_201_p4) c4_B0b_sub_201_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩) (by decide +kernel) c4_B0b_sub_201_p6 c4_B0b_sub_201_p7) c4_B0b_sub_201_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩) (by decide +kernel) c4_B0b_sub_201_p9 c4_B0b_sub_201_p10) c4_B0b_sub_201_p11)))

private theorem c4_B0b_sub_202_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15230164 15230164) (.lf 16517933 16594685)) (.spT (.lf 15224383 15224383) (.lf 16517933 16586619))) (.lf 21885508 21885508)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15218631 15218631) (.lf 16509867 16586630)) (.spT (.lf 15212908 15212908) (.lf 16501810 16578572))) (.lf 21868974 21868974)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27212098 27212098) (.lf 29794132 29943888)) (.spT (.lf 27191540 27191540) (.lf 29765051 29914806))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15207215 15207215) (.lf 16501810 16573167)) (.spT (.lf 15201550 15201550) (.lf 16493760 16565118))) (.lf 21852608 21852608)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15195915 15195915) (.lf 16485707 16554481)) (.spT (.lf 15190308 15190308) (.lf 16477661 16546436))) (.lf 21836408 21836408)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27171191 27171191) (.lf 29750531 29900238)) (.spT (.lf 27151049 27151049) (.lf 29736012 29871199))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15184730 15184730) (.lf 16469607 16541025)) (.spT (.lf 15179182 15179182) (.lf 16469607 16541025))) (.lf 21820375 21820375)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15173661 15173661) (.lf 16461566 16530404)) (.spT (.lf 15168170 15168170) (.lf 16453532 16522370))) (.lf 21804507 21804507)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27131113 27131113) (.lf 29706965 29842119)) (.spT (.lf 27111383 27111383) (.lf 29692467 29827621))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15162707 15162707) (.lf 16453532 16519821)) (.spT (.lf 15157272 15157272) (.lf 16445502 16511791))) (.lf 21788804 21788804)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15151866 15151866) (.lf 16437464 16503772)) (.spT (.lf 15146488 15146488) (.lf 16437464 16503772))) (.lf 21773264 21773264)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_202_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27091858 27091858) (.lf 29663485 29801195)) (.spT (.lf 27072536 27072536) (.lf 29649001 29786711))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_202 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15230164 15230164) (.lf 16517933 16594685)) (.spT (.lf 15224383 15224383) (.lf 16517933 16586619))) (.lf 21885508 21885508)) (.spT (.spC (.spT (.lf 15218631 15218631) (.lf 16509867 16586630)) (.spT (.lf 15212908 15212908) (.lf 16501810 16578572))) (.lf 21868974 21868974))) (.spC (.spT (.lf 27212098 27212098) (.lf 29794132 29943888)) (.spT (.lf 27191540 27191540) (.lf 29765051 29914806)))) (.spT (.spC (.spT (.spC (.spT (.lf 15207215 15207215) (.lf 16501810 16573167)) (.spT (.lf 15201550 15201550) (.lf 16493760 16565118))) (.lf 21852608 21852608)) (.spT (.spC (.spT (.lf 15195915 15195915) (.lf 16485707 16554481)) (.spT (.lf 15190308 15190308) (.lf 16477661 16546436))) (.lf 21836408 21836408))) (.spC (.spT (.lf 27171191 27171191) (.lf 29750531 29900238)) (.spT (.lf 27151049 27151049) (.lf 29736012 29871199))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15184730 15184730) (.lf 16469607 16541025)) (.spT (.lf 15179182 15179182) (.lf 16469607 16541025))) (.lf 21820375 21820375)) (.spT (.spC (.spT (.lf 15173661 15173661) (.lf 16461566 16530404)) (.spT (.lf 15168170 15168170) (.lf 16453532 16522370))) (.lf 21804507 21804507))) (.spC (.spT (.lf 27131113 27131113) (.lf 29706965 29842119)) (.spT (.lf 27111383 27111383) (.lf 29692467 29827621)))) (.spT (.spC (.spT (.spC (.spT (.lf 15162707 15162707) (.lf 16453532 16519821)) (.spT (.lf 15157272 15157272) (.lf 16445502 16511791))) (.lf 21788804 21788804)) (.spT (.spC (.spT (.lf 15151866 15151866) (.lf 16437464 16503772)) (.spT (.lf 15146488 15146488) (.lf 16437464 16503772))) (.lf 21773264 21773264))) (.spC (.spT (.lf 27091858 27091858) (.lf 29663485 29801195)) (.spT (.lf 27072536 27072536) (.lf 29649001 29786711)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩) (by decide +kernel) c4_B0b_sub_202_p0 c4_B0b_sub_202_p1) c4_B0b_sub_202_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩) (by decide +kernel) c4_B0b_sub_202_p3 c4_B0b_sub_202_p4) c4_B0b_sub_202_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩) (by decide +kernel) c4_B0b_sub_202_p6 c4_B0b_sub_202_p7) c4_B0b_sub_202_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩) (by decide +kernel) c4_B0b_sub_202_p9 c4_B0b_sub_202_p10) c4_B0b_sub_202_p11)))

private theorem c4_B0b_sub_203_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15141139 15141139) (.lf 16429440 16495925)) (.spT (.lf 15135818 15135818) (.lf 16421421 16487907))) (.lf 21757887 21757887)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15130525 15130525) (.lf 16413403 16481183)) (.spT (.lf 15125260 15125260) (.lf 16413403 16481183))) (.lf 21742672 21742672)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27053417 27053417) (.lf 29620050 29757852)) (.spT (.lf 27034499 27034499) (.lf 29605587 29743389))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15120024 15120024) (.lf 16405397 16471938)) (.spT (.lf 15114815 15114815) (.lf 16397390 16463931))) (.lf 21727619 21727619)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15109634 15109634) (.lf 16397386 16465220)) (.spT (.lf 15104481 15104481) (.lf 16389383 16457218))) (.lf 21712727 21712727)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27015782 27015782) (.lf 29591146 29714457)) (.spT (.lf 26997265 26997265) (.lf 29562262 29700015))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15099356 15099356) (.lf 16381393 16447990)) (.spT (.lf 15094259 15094259) (.lf 16381393 16447990))) (.lf 21697995 21697995)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15089189 15089189) (.lf 16373394 16441282)) (.spT (.lf 15084147 15084147) (.lf 16365403 16433291))) (.lf 21683422 21683422)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26978948 26978948) (.lf 29547848 29671133)) (.spT (.lf 26960828 26960828) (.lf 29533428 29656712))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15079133 15079133) (.lf 16365395 16430757)) (.spT (.lf 15074146 15074146) (.lf 16357408 16422770))) (.lf 21669008 21669008)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15069186 15069186) (.lf 16349425 16414792)) (.spT (.lf 15064254 15064254) (.lf 16349425 16406809))) (.lf 21654752 21654752)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_203_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26942905 26942905) (.lf 29504587 29627844)) (.spT (.lf 26925179 26925179) (.lf 29490187 29613444))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_203 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15141139 15141139) (.lf 16429440 16495925)) (.spT (.lf 15135818 15135818) (.lf 16421421 16487907))) (.lf 21757887 21757887)) (.spT (.spC (.spT (.lf 15130525 15130525) (.lf 16413403 16481183)) (.spT (.lf 15125260 15125260) (.lf 16413403 16481183))) (.lf 21742672 21742672))) (.spC (.spT (.lf 27053417 27053417) (.lf 29620050 29757852)) (.spT (.lf 27034499 27034499) (.lf 29605587 29743389)))) (.spT (.spC (.spT (.spC (.spT (.lf 15120024 15120024) (.lf 16405397 16471938)) (.spT (.lf 15114815 15114815) (.lf 16397390 16463931))) (.lf 21727619 21727619)) (.spT (.spC (.spT (.lf 15109634 15109634) (.lf 16397386 16465220)) (.spT (.lf 15104481 15104481) (.lf 16389383 16457218))) (.lf 21712727 21712727))) (.spC (.spT (.lf 27015782 27015782) (.lf 29591146 29714457)) (.spT (.lf 26997265 26997265) (.lf 29562262 29700015))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15099356 15099356) (.lf 16381393 16447990)) (.spT (.lf 15094259 15094259) (.lf 16381393 16447990))) (.lf 21697995 21697995)) (.spT (.spC (.spT (.lf 15089189 15089189) (.lf 16373394 16441282)) (.spT (.lf 15084147 15084147) (.lf 16365403 16433291))) (.lf 21683422 21683422))) (.spC (.spT (.lf 26978948 26978948) (.lf 29547848 29671133)) (.spT (.lf 26960828 26960828) (.lf 29533428 29656712)))) (.spT (.spC (.spT (.spC (.spT (.lf 15079133 15079133) (.lf 16365395 16430757)) (.spT (.lf 15074146 15074146) (.lf 16357408 16422770))) (.lf 21669008 21669008)) (.spT (.spC (.spT (.lf 15069186 15069186) (.lf 16349425 16414792)) (.spT (.lf 15064254 15064254) (.lf 16349425 16406809))) (.lf 21654752 21654752))) (.spC (.spT (.lf 26942905 26942905) (.lf 29504587 29627844)) (.spT (.lf 26925179 26925179) (.lf 29490187 29613444)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩) (by decide +kernel) c4_B0b_sub_203_p0 c4_B0b_sub_203_p1) c4_B0b_sub_203_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩) (by decide +kernel) c4_B0b_sub_203_p3 c4_B0b_sub_203_p4) c4_B0b_sub_203_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩) (by decide +kernel) c4_B0b_sub_203_p6 c4_B0b_sub_203_p7) c4_B0b_sub_203_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩) (by decide +kernel) c4_B0b_sub_203_p9 c4_B0b_sub_203_p10) c4_B0b_sub_203_p11)))

private theorem c4_B0b_sub_204_p0 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15059349 15059349) (.lf 16341481 16407896)) (.spT (.lf 15054472 15054472) (.lf 16333505 16399921))) (.lf 21640653 21640653)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p1 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15049621 15049621) (.lf 16333501 16397354)) (.spT (.lf 15044798 15044798) (.lf 16325530 16389382))) (.lf 21626710 21626710)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p2 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26907649 26907649) (.lf 29475858 29601671)) (.spT (.lf 26890313 26890313) (.lf 29447087 29572900))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p3 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15040002 15040002) (.lf 16317570 16380454)) (.spT (.lf 15035233 15035233) (.lf 16317570 16380454))) (.lf 21612924 21612924)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p4 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15030491 15030491) (.lf 16309595 16375052)) (.spT (.lf 15025776 15025776) (.lf 16309595 16367092))) (.lf 21599293 21599293)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p5 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26873172 26873172) (.lf 29432729 29554381)) (.spT (.lf 26856223 26856223) (.lf 29418358 29540010))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p6 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15021088 15021088) (.lf 16301639 16364567)) (.spT (.lf 15016426 15016426) (.lf 16293683 16356611))) (.lf 21585817 21585817)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p7 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15011792 15011792) (.lf 16293679 16348660)) (.spT (.lf 15007184 15007184) (.lf 16285727 16348660))) (.lf 21572494 21572494)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p8 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26839467 26839467) (.lf 29403993 29515376)) (.spT (.lf 26822902 26822902) (.lf 29375292 29501026))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p9 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15002603 15002603) (.lf 16285719 16343011)) (.spT (.lf 14998048 14998048) (.lf 16277771 16335063))) (.lf 21559326 21559326)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p10 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14993520 14993520) (.lf 16269827 16327122)) (.spT (.lf 14989018 14989018) (.lf 16269827 16327122))) (.lf 21546310 21546310)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_204_p11 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26806528 26806528) (.lf 29360942 29486627)) (.spT (.lf 26790344 26790344) (.lf 29346613 29457968))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_204 :
    evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15059349 15059349) (.lf 16341481 16407896)) (.spT (.lf 15054472 15054472) (.lf 16333505 16399921))) (.lf 21640653 21640653)) (.spT (.spC (.spT (.lf 15049621 15049621) (.lf 16333501 16397354)) (.spT (.lf 15044798 15044798) (.lf 16325530 16389382))) (.lf 21626710 21626710))) (.spC (.spT (.lf 26907649 26907649) (.lf 29475858 29601671)) (.spT (.lf 26890313 26890313) (.lf 29447087 29572900)))) (.spT (.spC (.spT (.spC (.spT (.lf 15040002 15040002) (.lf 16317570 16380454)) (.spT (.lf 15035233 15035233) (.lf 16317570 16380454))) (.lf 21612924 21612924)) (.spT (.spC (.spT (.lf 15030491 15030491) (.lf 16309595 16375052)) (.spT (.lf 15025776 15025776) (.lf 16309595 16367092))) (.lf 21599293 21599293))) (.spC (.spT (.lf 26873172 26873172) (.lf 29432729 29554381)) (.spT (.lf 26856223 26856223) (.lf 29418358 29540010))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15021088 15021088) (.lf 16301639 16364567)) (.spT (.lf 15016426 15016426) (.lf 16293683 16356611))) (.lf 21585817 21585817)) (.spT (.spC (.spT (.lf 15011792 15011792) (.lf 16293679 16348660)) (.spT (.lf 15007184 15007184) (.lf 16285727 16348660))) (.lf 21572494 21572494))) (.spC (.spT (.lf 26839467 26839467) (.lf 29403993 29515376)) (.spT (.lf 26822902 26822902) (.lf 29375292 29501026)))) (.spT (.spC (.spT (.spC (.spT (.lf 15002603 15002603) (.lf 16285719 16343011)) (.spT (.lf 14998048 14998048) (.lf 16277771 16335063))) (.lf 21559326 21559326)) (.spT (.spC (.spT (.lf 14993520 14993520) (.lf 16269827 16327122)) (.spT (.lf 14989018 14989018) (.lf 16269827 16327122))) (.lf 21546310 21546310))) (.spC (.spT (.lf 26806528 26806528) (.lf 29360942 29486627)) (.spT (.lf 26790344 26790344) (.lf 29346613 29457968)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩) (by decide +kernel) c4_B0b_sub_204_p0 c4_B0b_sub_204_p1) c4_B0b_sub_204_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩) (by decide +kernel) c4_B0b_sub_204_p3 c4_B0b_sub_204_p4) c4_B0b_sub_204_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩) (by decide +kernel) c4_B0b_sub_204_p6 c4_B0b_sub_204_p7) c4_B0b_sub_204_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩) (by decide +kernel) c4_B0b_sub_204_p9 c4_B0b_sub_204_p10) c4_B0b_sub_204_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 415475094 427024882) (.lf 503415827 519452387)) (.spT (.lf 409096037 418908616) (.lf 494618268 508839211))) (.spC (.spT (.lf 589695147 611930454) (.lf 632964183 657672007)) (.spT (.lf 580624462 599234850) (.lf 621924110 644178584)))) (.spT (.spC (.spT (.lf 401532955 411279729) (.lf 486706612 499929862)) (.spT (.lf 396553207 404162555) (.lf 480488875 491524168))) (.spC (.lf 607886769 625854967) (.spT (.lf 562937134 578535412) (.lf 605512212 622293130))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 796459724 833749714) (.lf 961244495 1015699565)) (.spT (.lf 772651428 801665869) (.lf 933516288 974199683))) (.spC (.spT (.lf 1118422806 1194048081) (.lf 1275189182 1369532831)) (.spT (.lf 1090408362 1145493919) (.lf 1167968789 1232179102)))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.spT (.lf 1427049682 1545354608) (.lf 1500306852 1630332926)) (.lf 1465550709 1563716984)) (.spC (.lf 1782415833 1966407998) (.lf 1748006261 1890706939))) (.spT (.spC (.spT (.lf 2046188509 2298037094) (.lf 2106135438 2373969870)) (.lf 2006686800 2195332651)) (.spC (.spT (.lf 2230105531 2530044526) (.spC (.lf 2358031803 2712496750) (.lf 2343351739 2676845166))) (.spT (.lf 2246882747 2488101486) (.lf 2305603003 2559404654))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15326701 15326701) (.lf 16625718 16703538)) (.spT (.lf 15320442 15320442) (.lf 16617596 16695416))) (.lf 22023913 22023913)) (.spT (.spC (.spT (.lf 15314213 15314213) (.lf 16606893 16686011)) (.spT (.lf 15308015 15308015) (.lf 16606893 16686011))) (.lf 22006008 22006008))) (.spC (.spT (.lf 27384189 27384189) (.lf 29983847 30131180)) (.spT (.lf 27361926 27361926) (.lf 29954594 30116553)))) (.spT (.spC (.spT (.spC (.spT (.lf 15301846 15301846) (.lf 16598792 16676659)) (.spT (.lf 15295708 15295708) (.lf 16590691 16668558))) (.lf 21988277 21988277)) (.spT (.spC (.spT (.lf 15289601 15289601) (.lf 16582582 16660468)) (.spT (.lf 15283523 15283523) (.lf 16574489 16652375))) (.lf 21970720 21970720))) (.spC (.spT (.lf 27339880 27339880) (.lf 29925370 30089900)) (.spT (.lf 27318050 27318050) (.lf 29910758 30060676))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15277475 15277475) (.lf 16574482 16651129)) (.spT (.lf 15271457 15271457) (.lf 16566392 16643039))) (.lf 21953336 21953336)) (.spT (.spC (.spT (.lf 15265469 15265469) (.lf 16558303 16637563)) (.spT (.lf 15259511 15259511) (.lf 16550222 16629482))) (.lf 21936123 21936123))) (.spC (.spT (.lf 27296434 27296434) (.lf 29881541 30031406)) (.spT (.lf 27275033 27275033) (.lf 29866958 30016822)))) (.spT (.spC (.spT (.spC (.spT (.lf 15253582 15253582) (.lf 16550210 16622747)) (.spT (.lf 15247684 15247684) (.lf 16542137 16614674))) (.lf 21919081 21919081)) (.spT (.spC (.spT (.lf 15241814 15241814) (.lf 16534060 16610776)) (.spT (.lf 15235974 15235974) (.lf 16525991 16602706))) (.lf 21902210 21902210))) (.spC (.spT (.lf 27253843 27253843) (.lf 29837791 29987607)) (.spT (.lf 27232865 27232865) (.lf 29808666 29958482)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15230164 15230164) (.lf 16517933 16594685)) (.spT (.lf 15224383 15224383) (.lf 16517933 16586619))) (.lf 21885508 21885508)) (.spT (.spC (.spT (.lf 15218631 15218631) (.lf 16509867 16586630)) (.spT (.lf 15212908 15212908) (.lf 16501810 16578572))) (.lf 21868974 21868974))) (.spC (.spT (.lf 27212098 27212098) (.lf 29794132 29943888)) (.spT (.lf 27191540 27191540) (.lf 29765051 29914806)))) (.spT (.spC (.spT (.spC (.spT (.lf 15207215 15207215) (.lf 16501810 16573167)) (.spT (.lf 15201550 15201550) (.lf 16493760 16565118))) (.lf 21852608 21852608)) (.spT (.spC (.spT (.lf 15195915 15195915) (.lf 16485707 16554481)) (.spT (.lf 15190308 15190308) (.lf 16477661 16546436))) (.lf 21836408 21836408))) (.spC (.spT (.lf 27171191 27171191) (.lf 29750531 29900238)) (.spT (.lf 27151049 27151049) (.lf 29736012 29871199))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15184730 15184730) (.lf 16469607 16541025)) (.spT (.lf 15179182 15179182) (.lf 16469607 16541025))) (.lf 21820375 21820375)) (.spT (.spC (.spT (.lf 15173661 15173661) (.lf 16461566 16530404)) (.spT (.lf 15168170 15168170) (.lf 16453532 16522370))) (.lf 21804507 21804507))) (.spC (.spT (.lf 27131113 27131113) (.lf 29706965 29842119)) (.spT (.lf 27111383 27111383) (.lf 29692467 29827621)))) (.spT (.spC (.spT (.spC (.spT (.lf 15162707 15162707) (.lf 16453532 16519821)) (.spT (.lf 15157272 15157272) (.lf 16445502 16511791))) (.lf 21788804 21788804)) (.spT (.spC (.spT (.lf 15151866 15151866) (.lf 16437464 16503772)) (.spT (.lf 15146488 15146488) (.lf 16437464 16503772))) (.lf 21773264 21773264))) (.spC (.spT (.lf 27091858 27091858) (.lf 29663485 29801195)) (.spT (.lf 27072536 27072536) (.lf 29649001 29786711)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15141139 15141139) (.lf 16429440 16495925)) (.spT (.lf 15135818 15135818) (.lf 16421421 16487907))) (.lf 21757887 21757887)) (.spT (.spC (.spT (.lf 15130525 15130525) (.lf 16413403 16481183)) (.spT (.lf 15125260 15125260) (.lf 16413403 16481183))) (.lf 21742672 21742672))) (.spC (.spT (.lf 27053417 27053417) (.lf 29620050 29757852)) (.spT (.lf 27034499 27034499) (.lf 29605587 29743389)))) (.spT (.spC (.spT (.spC (.spT (.lf 15120024 15120024) (.lf 16405397 16471938)) (.spT (.lf 15114815 15114815) (.lf 16397390 16463931))) (.lf 21727619 21727619)) (.spT (.spC (.spT (.lf 15109634 15109634) (.lf 16397386 16465220)) (.spT (.lf 15104481 15104481) (.lf 16389383 16457218))) (.lf 21712727 21712727))) (.spC (.spT (.lf 27015782 27015782) (.lf 29591146 29714457)) (.spT (.lf 26997265 26997265) (.lf 29562262 29700015))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15099356 15099356) (.lf 16381393 16447990)) (.spT (.lf 15094259 15094259) (.lf 16381393 16447990))) (.lf 21697995 21697995)) (.spT (.spC (.spT (.lf 15089189 15089189) (.lf 16373394 16441282)) (.spT (.lf 15084147 15084147) (.lf 16365403 16433291))) (.lf 21683422 21683422))) (.spC (.spT (.lf 26978948 26978948) (.lf 29547848 29671133)) (.spT (.lf 26960828 26960828) (.lf 29533428 29656712)))) (.spT (.spC (.spT (.spC (.spT (.lf 15079133 15079133) (.lf 16365395 16430757)) (.spT (.lf 15074146 15074146) (.lf 16357408 16422770))) (.lf 21669008 21669008)) (.spT (.spC (.spT (.lf 15069186 15069186) (.lf 16349425 16414792)) (.spT (.lf 15064254 15064254) (.lf 16349425 16406809))) (.lf 21654752 21654752))) (.spC (.spT (.lf 26942905 26942905) (.lf 29504587 29627844)) (.spT (.lf 26925179 26925179) (.lf 29490187 29613444)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15059349 15059349) (.lf 16341481 16407896)) (.spT (.lf 15054472 15054472) (.lf 16333505 16399921))) (.lf 21640653 21640653)) (.spT (.spC (.spT (.lf 15049621 15049621) (.lf 16333501 16397354)) (.spT (.lf 15044798 15044798) (.lf 16325530 16389382))) (.lf 21626710 21626710))) (.spC (.spT (.lf 26907649 26907649) (.lf 29475858 29601671)) (.spT (.lf 26890313 26890313) (.lf 29447087 29572900)))) (.spT (.spC (.spT (.spC (.spT (.lf 15040002 15040002) (.lf 16317570 16380454)) (.spT (.lf 15035233 15035233) (.lf 16317570 16380454))) (.lf 21612924 21612924)) (.spT (.spC (.spT (.lf 15030491 15030491) (.lf 16309595 16375052)) (.spT (.lf 15025776 15025776) (.lf 16309595 16367092))) (.lf 21599293 21599293))) (.spC (.spT (.lf 26873172 26873172) (.lf 29432729 29554381)) (.spT (.lf 26856223 26856223) (.lf 29418358 29540010))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15021088 15021088) (.lf 16301639 16364567)) (.spT (.lf 15016426 15016426) (.lf 16293683 16356611))) (.lf 21585817 21585817)) (.spT (.spC (.spT (.lf 15011792 15011792) (.lf 16293679 16348660)) (.spT (.lf 15007184 15007184) (.lf 16285727 16348660))) (.lf 21572494 21572494))) (.spC (.spT (.lf 26839467 26839467) (.lf 29403993 29515376)) (.spT (.lf 26822902 26822902) (.lf 29375292 29501026)))) (.spT (.spC (.spT (.spC (.spT (.lf 15002603 15002603) (.lf 16285719 16343011)) (.spT (.lf 14998048 14998048) (.lf 16277771 16335063))) (.lf 21559326 21559326)) (.spT (.spC (.spT (.lf 14993520 14993520) (.lf 16269827 16327122)) (.spT (.lf 14989018 14989018) (.lf 16269827 16327122))) (.lf 21546310 21546310))) (.spC (.spT (.lf 26806528 26806528) (.lf 29360942 29486627)) (.spT (.lf 26790344 26790344) (.lf 29346613 29457968)))))) = true) :=
  ⟨c4_B0b_sub_197, c4_B0b_sub_198, c4_B0b_sub_199, c4_B0b_bot_s2_1, c4_B0b_sub_201, c4_B0b_sub_202, c4_B0b_sub_203, c4_B0b_sub_204⟩
