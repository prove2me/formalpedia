-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P10_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:17:30.910676+00:00
-- url     : https://prove2.me/submissions/59158d12-705c-4521-a2c8-b346e5813636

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_178_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 417162328 432891474) (.lf 461311257 479743398)) (.spT (.lf 409872113 423409120) (.lf 453249507 469442273))) (.spC (.lf 628484751 659208572) (.lf 624802223 651843517))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_178_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 404036219 416037084) (.lf 446795992 460542153)) (.spT (.lf 398555108 409280823) (.lf 440734806 453182142))) (.spC (.lf 610355383 631483706) (.lf 610355383 631483706))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_178 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 417162328 432891474) (.lf 461311257 479743398)) (.spT (.lf 409872113 423409120) (.lf 453249507 469442273))) (.spC (.lf 628484751 659208572) (.lf 624802223 651843517))) (.spT (.spC (.spT (.lf 404036219 416037084) (.lf 446795992 460542153)) (.spT (.lf 398555108 409280823) (.lf 440734806 453182142))) (.spC (.lf 610355383 631483706) (.lf 610355383 631483706)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B0d_sub_178_p0 c4_B0d_sub_178_p1)

theorem c4_B0d_sub_179 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 798319524 841858138) (.lf 963489080 1025953373)) (.spT (.lf 775152111 808738201) (.lf 936711892 984528636))) (.spC (.spT (.lf 1121215168 1204251210) (.lf 1198459636 1295540127)) (.spT (.lf 1092954555 1155411955) (.lf 1170696093 1240013040)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_180_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1481639061 1607924824) (.lf 1481639061 1607924824)) (.spC (.lf 1760237859 1937177948) (.lf 1760237859 1937177948))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_180_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 2040412942 2305767708) (.lf 2020679741 2254461386)) (.spC (.spT (.lf 2282707454 2617124082) (.lf 2337233406 2688427250)) (.lf 2261735934 2554209522))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_180 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1481639061 1607924824) (.lf 1481639061 1607924824)) (.spC (.lf 1760237859 1937177948) (.lf 1760237859 1937177948))) (.spT (.spC (.lf 2040412942 2305767708) (.lf 2020679741 2254461386)) (.spC (.spT (.lf 2282707454 2617124082) (.lf 2337233406 2688427250)) (.lf 2261735934 2554209522)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0d_sub_180_p0 c4_B0d_sub_180_p1)

theorem c4_B0d_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0d_sub_182_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15489322 15489322) (.lf 16734336 16916688)) (.spT (.lf 15482996 15482996) (.lf 16726169 16908521))) (.lf 22257593 22257593)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15476701 15476701) (.lf 16718002 16901678)) (.spT (.lf 15470437 15470437) (.lf 16718002 16893514))) (.lf 22239498 22239498)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27674743 27674743) (.lf 30169737 30517647)) (.spT (.lf 27652244 27652244) (.lf 30155005 30488184))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15464203 15464203) (.lf 16709839 16884192)) (.spT (.lf 15458000 15458000) (.lf 16701683 16876037))) (.lf 22221579 22221579)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15451828 15451828) (.lf 16693532 16869216)) (.spT (.lf 15445685 15445685) (.lf 16685381 16861065))) (.lf 22203836 22203836)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27629964 27629964) (.lf 30125571 30458627)) (.spT (.lf 27607902 27607902) (.lf 30110869 30443925))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15439573 15439573) (.lf 16685409 16861218)) (.spT (.lf 15433492 15433492) (.lf 16677266 16853075))) (.lf 22186267 22186267)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15427440 15427440) (.lf 16669123 16842338)) (.spT (.lf 15421419 15421419) (.lf 16660987 16834203))) (.lf 22168872 22168872)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27586058 27586058) (.lf 30081528 30414492)) (.spT (.lf 27564429 27564429) (.lf 30066847 30385130))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15415427 15415427) (.lf 16660979 16834302)) (.spT (.lf 15409466 15409466) (.lf 16652848 16826171))) (.lf 22151649 22151649)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15403534 15403534) (.lf 16644717 16815451)) (.spT (.lf 15397632 15397632) (.lf 16636594 16807327))) (.lf 22134599 22134599)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_182_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27543015 27543015) (.lf 30037485 30358297)) (.spT (.lf 27521814 27521814) (.lf 30022825 30343637))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_182 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15489322 15489322) (.lf 16734336 16916688)) (.spT (.lf 15482996 15482996) (.lf 16726169 16908521))) (.lf 22257593 22257593)) (.spT (.spC (.spT (.lf 15476701 15476701) (.lf 16718002 16901678)) (.spT (.lf 15470437 15470437) (.lf 16718002 16893514))) (.lf 22239498 22239498))) (.spC (.spT (.lf 27674743 27674743) (.lf 30169737 30517647)) (.spT (.lf 27652244 27652244) (.lf 30155005 30488184)))) (.spT (.spC (.spT (.spC (.spT (.lf 15464203 15464203) (.lf 16709839 16884192)) (.spT (.lf 15458000 15458000) (.lf 16701683 16876037))) (.lf 22221579 22221579)) (.spT (.spC (.spT (.lf 15451828 15451828) (.lf 16693532 16869216)) (.spT (.lf 15445685 15445685) (.lf 16685381 16861065))) (.lf 22203836 22203836))) (.spC (.spT (.lf 27629964 27629964) (.lf 30125571 30458627)) (.spT (.lf 27607902 27607902) (.lf 30110869 30443925))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15439573 15439573) (.lf 16685409 16861218)) (.spT (.lf 15433492 15433492) (.lf 16677266 16853075))) (.lf 22186267 22186267)) (.spT (.spC (.spT (.lf 15427440 15427440) (.lf 16669123 16842338)) (.spT (.lf 15421419 15421419) (.lf 16660987 16834203))) (.lf 22168872 22168872))) (.spC (.spT (.lf 27586058 27586058) (.lf 30081528 30414492)) (.spT (.lf 27564429 27564429) (.lf 30066847 30385130)))) (.spT (.spC (.spT (.spC (.spT (.lf 15415427 15415427) (.lf 16660979 16834302)) (.spT (.lf 15409466 15409466) (.lf 16652848 16826171))) (.lf 22151649 22151649)) (.spT (.spC (.spT (.lf 15403534 15403534) (.lf 16644717 16815451)) (.spT (.lf 15397632 15397632) (.lf 16636594 16807327))) (.lf 22134599 22134599))) (.spC (.spT (.lf 27543015 27543015) (.lf 30037485 30358297)) (.spT (.lf 27521814 27521814) (.lf 30022825 30343637)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237454348297659907328794689536, 0, true⟩) (by decide +kernel) c4_B0d_sub_182_p0 c4_B0d_sub_182_p1) c4_B0d_sub_182_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237609090802570579863157080064, 0, true⟩) (by decide +kernel) c4_B0d_sub_182_p3 c4_B0d_sub_182_p4) c4_B0d_sub_182_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237763833307481252397519470592, 0, true⟩) (by decide +kernel) c4_B0d_sub_182_p6 c4_B0d_sub_182_p7) c4_B0d_sub_182_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237918575812391924931881861120, 0, true⟩) (by decide +kernel) c4_B0d_sub_182_p9 c4_B0d_sub_182_p10) c4_B0d_sub_182_p11)))

private theorem c4_B0d_sub_183_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15391760 15391760) (.lf 16636637 16807469)) (.spT (.lf 15385918 15385918) (.lf 16628518 16799350))) (.lf 22117719 22117719)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15380105 15380105) (.lf 16620402 16792555)) (.spT (.lf 15374322 15374322) (.lf 16620402 16784440))) (.lf 22101010 22101010)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27500826 27500826) (.lf 29993599 30314319)) (.spT (.lf 27480050 27480050) (.lf 29978961 30285043))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15368568 15368568) (.lf 16612287 16780607)) (.spT (.lf 15362843 15362843) (.lf 16604179 16772499))) (.lf 22084470 22084470)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15357148 15357148) (.lf 16596072 16765706)) (.spT (.lf 15351482 15351482) (.lf 16596072 16757603))) (.lf 22068099 22068099)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27459485 27459485) (.lf 29949699 30258333)) (.spT (.lf 27439129 27439129) (.lf 29935075 30243709))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15345845 15345845) (.lf 16587940 16749594)) (.spT (.lf 15340237 15340237) (.lf 16579845 16741498))) (.lf 22051896 22051896)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15334658 15334658) (.lf 16571749 16733416)) (.spT (.lf 15329108 15329108) (.lf 16571749 16733416))) (.lf 22035859 22035859)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27418982 27418982) (.lf 29905806 30214360)) (.spT (.lf 27399043 27399043) (.lf 29891203 30199758))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15323587 15323587) (.lf 16563665 16720236)) (.spT (.lf 15318095 15318095) (.lf 16563665 16720236))) (.lf 22019989 22019989)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15312632 15312632) (.lf 16555578 16714764)) (.spT (.lf 15307197 15307197) (.lf 16547498 16706684))) (.lf 22004285 22004285)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_183_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27379310 27379310) (.lf 29876622 30173096)) (.spT (.lf 27359783 27359783) (.lf 29847460 30143934))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_183 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15391760 15391760) (.lf 16636637 16807469)) (.spT (.lf 15385918 15385918) (.lf 16628518 16799350))) (.lf 22117719 22117719)) (.spT (.spC (.spT (.lf 15380105 15380105) (.lf 16620402 16792555)) (.spT (.lf 15374322 15374322) (.lf 16620402 16784440))) (.lf 22101010 22101010))) (.spC (.spT (.lf 27500826 27500826) (.lf 29993599 30314319)) (.spT (.lf 27480050 27480050) (.lf 29978961 30285043)))) (.spT (.spC (.spT (.spC (.spT (.lf 15368568 15368568) (.lf 16612287 16780607)) (.spT (.lf 15362843 15362843) (.lf 16604179 16772499))) (.lf 22084470 22084470)) (.spT (.spC (.spT (.lf 15357148 15357148) (.lf 16596072 16765706)) (.spT (.lf 15351482 15351482) (.lf 16596072 16757603))) (.lf 22068099 22068099))) (.spC (.spT (.lf 27459485 27459485) (.lf 29949699 30258333)) (.spT (.lf 27439129 27439129) (.lf 29935075 30243709))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15345845 15345845) (.lf 16587940 16749594)) (.spT (.lf 15340237 15340237) (.lf 16579845 16741498))) (.lf 22051896 22051896)) (.spT (.spC (.spT (.lf 15334658 15334658) (.lf 16571749 16733416)) (.spT (.lf 15329108 15329108) (.lf 16571749 16733416))) (.lf 22035859 22035859))) (.spC (.spT (.lf 27418982 27418982) (.lf 29905806 30214360)) (.spT (.lf 27399043 27399043) (.lf 29891203 30199758)))) (.spT (.spC (.spT (.spC (.spT (.lf 15323587 15323587) (.lf 16563665 16720236)) (.spT (.lf 15318095 15318095) (.lf 16563665 16720236))) (.lf 22019989 22019989)) (.spT (.spC (.spT (.lf 15312632 15312632) (.lf 16555578 16714764)) (.spT (.lf 15307197 15307197) (.lf 16547498 16706684))) (.lf 22004285 22004285))) (.spC (.spT (.lf 27379310 27379310) (.lf 29876622 30173096)) (.spT (.lf 27359783 27359783) (.lf 29847460 30143934)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238073318317302597466244251648, 0, true⟩) (by decide +kernel) c4_B0d_sub_183_p0 c4_B0d_sub_183_p1) c4_B0d_sub_183_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238228060822213270000606642176, 0, true⟩) (by decide +kernel) c4_B0d_sub_183_p3 c4_B0d_sub_183_p4) c4_B0d_sub_183_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238382803327123942534969032704, 0, true⟩) (by decide +kernel) c4_B0d_sub_183_p6 c4_B0d_sub_183_p7) c4_B0d_sub_183_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238537545832034615069331423232, 0, true⟩) (by decide +kernel) c4_B0d_sub_183_p9 c4_B0d_sub_183_p10) c4_B0d_sub_183_p11)))

private theorem c4_B0d_sub_184_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15301791 15301791) (.lf 16539590 16697680)) (.spT (.lf 15296414 15296414) (.lf 16539590 16689604))) (.lf 21988745 21988745)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15291064 15291064) (.lf 16531514 16688328)) (.spT (.lf 15285744 15285744) (.lf 16523446 16680260))) (.lf 21973369 21973369)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27340461 27340461) (.lf 29833197 30129696)) (.spT (.lf 27321343 27321343) (.lf 29818637 30100576))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15280452 15280452) (.lf 16523438 16673575)) (.spT (.lf 15275188 15275188) (.lf 16515374 16665511))) (.lf 21958156 21958156)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15269952 15269952) (.lf 16507314 16657464)) (.spT (.lf 15264744 15264744) (.lf 16507314 16657464))) (.lf 21943106 21943106)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27302428 27302428) (.lf 29789517 30085925)) (.spT (.lf 27283714 27283714) (.lf 29774978 30056848))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15259565 15259565) (.lf 16491217 16644303)) (.spT (.lf 15254413 15254413) (.lf 16491217 16644303))) (.lf 21928217 21928217)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15249290 15249290) (.lf 16491213 16638853)) (.spT (.lf 15244194 15244194) (.lf 16483165 16630804))) (.lf 21913489 21913489)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27265202 27265202) (.lf 29760468 30044862)) (.spT (.lf 27246890 27246890) (.lf 29731420 30015813))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15239127 15239127) (.lf 16475112 16622835)) (.spT (.lf 15234087 15234087) (.lf 16475112 16622835))) (.lf 21898922 21898922)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15229075 15229075) (.lf 16467072 16613513)) (.spT (.lf 15224090 15224090) (.lf 16467072 16613513))) (.lf 21884515 21884515)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_184_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27228778 27228778) (.lf 29716895 29986694)) (.spT (.lf 27210864 27210864) (.lf 29702392 29972191))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_184 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15301791 15301791) (.lf 16539590 16697680)) (.spT (.lf 15296414 15296414) (.lf 16539590 16689604))) (.lf 21988745 21988745)) (.spT (.spC (.spT (.lf 15291064 15291064) (.lf 16531514 16688328)) (.spT (.lf 15285744 15285744) (.lf 16523446 16680260))) (.lf 21973369 21973369))) (.spC (.spT (.lf 27340461 27340461) (.lf 29833197 30129696)) (.spT (.lf 27321343 27321343) (.lf 29818637 30100576)))) (.spT (.spC (.spT (.spC (.spT (.lf 15280452 15280452) (.lf 16523438 16673575)) (.spT (.lf 15275188 15275188) (.lf 16515374 16665511))) (.lf 21958156 21958156)) (.spT (.spC (.spT (.lf 15269952 15269952) (.lf 16507314 16657464)) (.spT (.lf 15264744 15264744) (.lf 16507314 16657464))) (.lf 21943106 21943106))) (.spC (.spT (.lf 27302428 27302428) (.lf 29789517 30085925)) (.spT (.lf 27283714 27283714) (.lf 29774978 30056848))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15259565 15259565) (.lf 16491217 16644303)) (.spT (.lf 15254413 15254413) (.lf 16491217 16644303))) (.lf 21928217 21928217)) (.spT (.spC (.spT (.lf 15249290 15249290) (.lf 16491213 16638853)) (.spT (.lf 15244194 15244194) (.lf 16483165 16630804))) (.lf 21913489 21913489))) (.spC (.spT (.lf 27265202 27265202) (.lf 29760468 30044862)) (.spT (.lf 27246890 27246890) (.lf 29731420 30015813)))) (.spT (.spC (.spT (.spC (.spT (.lf 15239127 15239127) (.lf 16475112 16622835)) (.spT (.lf 15234087 15234087) (.lf 16475112 16622835))) (.lf 21898922 21898922)) (.spT (.spC (.spT (.lf 15229075 15229075) (.lf 16467072 16613513)) (.spT (.lf 15224090 15224090) (.lf 16467072 16613513))) (.lf 21884515 21884515))) (.spC (.spT (.lf 27228778 27228778) (.lf 29716895 29986694)) (.spT (.lf 27210864 27210864) (.lf 29702392 29972191)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238692288336945287603693813760, 0, true⟩) (by decide +kernel) c4_B0d_sub_184_p0 c4_B0d_sub_184_p1) c4_B0d_sub_184_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238847030841855960138056204288, 0, true⟩) (by decide +kernel) c4_B0d_sub_184_p3 c4_B0d_sub_184_p4) c4_B0d_sub_184_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239001773346766632672418594816, 0, true⟩) (by decide +kernel) c4_B0d_sub_184_p6 c4_B0d_sub_184_p7) c4_B0d_sub_184_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239156515851677305206780985344, 0, true⟩) (by decide +kernel) c4_B0d_sub_184_p9 c4_B0d_sub_184_p10) c4_B0d_sub_184_p11)))

private theorem c4_B0d_sub_185_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15219133 15219133) (.lf 16461569 16605551)) (.spT (.lf 15214204 15214204) (.lf 16453527 16597509))) (.lf 21870266 21870266)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15209302 15209302) (.lf 16450955 16589486)) (.spT (.lf 15204428 15204428) (.lf 16442926 16581457))) (.lf 21856176 21856176)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27193147 27193147) (.lf 29687818 29957605)) (.spT (.lf 27175628 27175628) (.lf 29658840 29928627))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15199581 15199581) (.lf 16442934 16578954)) (.spT (.lf 15194761 15194761) (.lf 16434909 16570929))) (.lf 21842243 21842243)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15189969 15189969) (.lf 16426885 16570938)) (.spT (.lf 15185204 15185204) (.lf 16426885 16562917))) (.lf 21828468 21828468)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27158304 27158304) (.lf 29644379 29916699)) (.spT (.lf 27141176 27141176) (.lf 29629904 29887749))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15180466 15180466) (.lf 16410851 16552412)) (.spT (.lf 15175755 15175755) (.lf 16418864 16552412))) (.lf 21814849 21814849)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15171071 15171071) (.lf 16410847 16544409)) (.spT (.lf 15166415 15166415) (.lf 16410847 16544409))) (.lf 21801385 21801385)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27124242 27124242) (.lf 29615437 29873212)) (.spT (.lf 27107501 27107501) (.lf 29600983 29858758))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15161785 15161785) (.lf 16402837 16536460)) (.spT (.lf 15157182 15157182) (.lf 16394832 16528455))) (.lf 21788076 21788076)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15152606 15152606) (.lf 16394828 16527171)) (.spT (.lf 15148056 15148056) (.lf 16386827 16519170))) (.lf 21774922 21774922)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_185_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27090954 27090954) (.lf 29586530 29832386)) (.spT (.lf 27074598 27074598) (.lf 29557651 29817946))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_185 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15219133 15219133) (.lf 16461569 16605551)) (.spT (.lf 15214204 15214204) (.lf 16453527 16597509))) (.lf 21870266 21870266)) (.spT (.spC (.spT (.lf 15209302 15209302) (.lf 16450955 16589486)) (.spT (.lf 15204428 15204428) (.lf 16442926 16581457))) (.lf 21856176 21856176))) (.spC (.spT (.lf 27193147 27193147) (.lf 29687818 29957605)) (.spT (.lf 27175628 27175628) (.lf 29658840 29928627)))) (.spT (.spC (.spT (.spC (.spT (.lf 15199581 15199581) (.lf 16442934 16578954)) (.spT (.lf 15194761 15194761) (.lf 16434909 16570929))) (.lf 21842243 21842243)) (.spT (.spC (.spT (.lf 15189969 15189969) (.lf 16426885 16570938)) (.spT (.lf 15185204 15185204) (.lf 16426885 16562917))) (.lf 21828468 21828468))) (.spC (.spT (.lf 27158304 27158304) (.lf 29644379 29916699)) (.spT (.lf 27141176 27141176) (.lf 29629904 29887749))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15180466 15180466) (.lf 16410851 16552412)) (.spT (.lf 15175755 15175755) (.lf 16418864 16552412))) (.lf 21814849 21814849)) (.spT (.spC (.spT (.lf 15171071 15171071) (.lf 16410847 16544409)) (.spT (.lf 15166415 15166415) (.lf 16410847 16544409))) (.lf 21801385 21801385))) (.spC (.spT (.lf 27124242 27124242) (.lf 29615437 29873212)) (.spT (.lf 27107501 27107501) (.lf 29600983 29858758)))) (.spT (.spC (.spT (.spC (.spT (.lf 15161785 15161785) (.lf 16402837 16536460)) (.spT (.lf 15157182 15157182) (.lf 16394832 16528455))) (.lf 21788076 21788076)) (.spT (.spC (.spT (.lf 15152606 15152606) (.lf 16394828 16527171)) (.spT (.lf 15148056 15148056) (.lf 16386827 16519170))) (.lf 21774922 21774922))) (.spC (.spT (.lf 27090954 27090954) (.lf 29586530 29832386)) (.spT (.lf 27074598 27074598) (.lf 29557651 29817946)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239311258356587977741143375872, 0, true⟩) (by decide +kernel) c4_B0d_sub_185_p0 c4_B0d_sub_185_p1) c4_B0d_sub_185_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239466000861498650275505766400, 0, true⟩) (by decide +kernel) c4_B0d_sub_185_p3 c4_B0d_sub_185_p4) c4_B0d_sub_185_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239620743366409322809868156928, 0, true⟩) (by decide +kernel) c4_B0d_sub_185_p6 c4_B0d_sub_185_p7) c4_B0d_sub_185_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239775485871319995344230547456, 0, true⟩) (by decide +kernel) c4_B0d_sub_185_p9 c4_B0d_sub_185_p10) c4_B0d_sub_185_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 417162328 432891474) (.lf 461311257 479743398)) (.spT (.lf 409872113 423409120) (.lf 453249507 469442273))) (.spC (.lf 628484751 659208572) (.lf 624802223 651843517))) (.spT (.spC (.spT (.lf 404036219 416037084) (.lf 446795992 460542153)) (.spT (.lf 398555108 409280823) (.lf 440734806 453182142))) (.spC (.lf 610355383 631483706) (.lf 610355383 631483706)))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 798319524 841858138) (.lf 963489080 1025953373)) (.spT (.lf 775152111 808738201) (.lf 936711892 984528636))) (.spC (.spT (.lf 1121215168 1204251210) (.lf 1198459636 1295540127)) (.spT (.lf 1092954555 1155411955) (.lf 1170696093 1240013040)))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1481639061 1607924824) (.lf 1481639061 1607924824)) (.spC (.lf 1760237859 1937177948) (.lf 1760237859 1937177948))) (.spT (.spC (.lf 2040412942 2305767708) (.lf 2020679741 2254461386)) (.spC (.spT (.lf 2282707454 2617124082) (.lf 2337233406 2688427250)) (.lf 2261735934 2554209522)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15489322 15489322) (.lf 16734336 16916688)) (.spT (.lf 15482996 15482996) (.lf 16726169 16908521))) (.lf 22257593 22257593)) (.spT (.spC (.spT (.lf 15476701 15476701) (.lf 16718002 16901678)) (.spT (.lf 15470437 15470437) (.lf 16718002 16893514))) (.lf 22239498 22239498))) (.spC (.spT (.lf 27674743 27674743) (.lf 30169737 30517647)) (.spT (.lf 27652244 27652244) (.lf 30155005 30488184)))) (.spT (.spC (.spT (.spC (.spT (.lf 15464203 15464203) (.lf 16709839 16884192)) (.spT (.lf 15458000 15458000) (.lf 16701683 16876037))) (.lf 22221579 22221579)) (.spT (.spC (.spT (.lf 15451828 15451828) (.lf 16693532 16869216)) (.spT (.lf 15445685 15445685) (.lf 16685381 16861065))) (.lf 22203836 22203836))) (.spC (.spT (.lf 27629964 27629964) (.lf 30125571 30458627)) (.spT (.lf 27607902 27607902) (.lf 30110869 30443925))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15439573 15439573) (.lf 16685409 16861218)) (.spT (.lf 15433492 15433492) (.lf 16677266 16853075))) (.lf 22186267 22186267)) (.spT (.spC (.spT (.lf 15427440 15427440) (.lf 16669123 16842338)) (.spT (.lf 15421419 15421419) (.lf 16660987 16834203))) (.lf 22168872 22168872))) (.spC (.spT (.lf 27586058 27586058) (.lf 30081528 30414492)) (.spT (.lf 27564429 27564429) (.lf 30066847 30385130)))) (.spT (.spC (.spT (.spC (.spT (.lf 15415427 15415427) (.lf 16660979 16834302)) (.spT (.lf 15409466 15409466) (.lf 16652848 16826171))) (.lf 22151649 22151649)) (.spT (.spC (.spT (.lf 15403534 15403534) (.lf 16644717 16815451)) (.spT (.lf 15397632 15397632) (.lf 16636594 16807327))) (.lf 22134599 22134599))) (.spC (.spT (.lf 27543015 27543015) (.lf 30037485 30358297)) (.spT (.lf 27521814 27521814) (.lf 30022825 30343637)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15391760 15391760) (.lf 16636637 16807469)) (.spT (.lf 15385918 15385918) (.lf 16628518 16799350))) (.lf 22117719 22117719)) (.spT (.spC (.spT (.lf 15380105 15380105) (.lf 16620402 16792555)) (.spT (.lf 15374322 15374322) (.lf 16620402 16784440))) (.lf 22101010 22101010))) (.spC (.spT (.lf 27500826 27500826) (.lf 29993599 30314319)) (.spT (.lf 27480050 27480050) (.lf 29978961 30285043)))) (.spT (.spC (.spT (.spC (.spT (.lf 15368568 15368568) (.lf 16612287 16780607)) (.spT (.lf 15362843 15362843) (.lf 16604179 16772499))) (.lf 22084470 22084470)) (.spT (.spC (.spT (.lf 15357148 15357148) (.lf 16596072 16765706)) (.spT (.lf 15351482 15351482) (.lf 16596072 16757603))) (.lf 22068099 22068099))) (.spC (.spT (.lf 27459485 27459485) (.lf 29949699 30258333)) (.spT (.lf 27439129 27439129) (.lf 29935075 30243709))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15345845 15345845) (.lf 16587940 16749594)) (.spT (.lf 15340237 15340237) (.lf 16579845 16741498))) (.lf 22051896 22051896)) (.spT (.spC (.spT (.lf 15334658 15334658) (.lf 16571749 16733416)) (.spT (.lf 15329108 15329108) (.lf 16571749 16733416))) (.lf 22035859 22035859))) (.spC (.spT (.lf 27418982 27418982) (.lf 29905806 30214360)) (.spT (.lf 27399043 27399043) (.lf 29891203 30199758)))) (.spT (.spC (.spT (.spC (.spT (.lf 15323587 15323587) (.lf 16563665 16720236)) (.spT (.lf 15318095 15318095) (.lf 16563665 16720236))) (.lf 22019989 22019989)) (.spT (.spC (.spT (.lf 15312632 15312632) (.lf 16555578 16714764)) (.spT (.lf 15307197 15307197) (.lf 16547498 16706684))) (.lf 22004285 22004285))) (.spC (.spT (.lf 27379310 27379310) (.lf 29876622 30173096)) (.spT (.lf 27359783 27359783) (.lf 29847460 30143934)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15301791 15301791) (.lf 16539590 16697680)) (.spT (.lf 15296414 15296414) (.lf 16539590 16689604))) (.lf 21988745 21988745)) (.spT (.spC (.spT (.lf 15291064 15291064) (.lf 16531514 16688328)) (.spT (.lf 15285744 15285744) (.lf 16523446 16680260))) (.lf 21973369 21973369))) (.spC (.spT (.lf 27340461 27340461) (.lf 29833197 30129696)) (.spT (.lf 27321343 27321343) (.lf 29818637 30100576)))) (.spT (.spC (.spT (.spC (.spT (.lf 15280452 15280452) (.lf 16523438 16673575)) (.spT (.lf 15275188 15275188) (.lf 16515374 16665511))) (.lf 21958156 21958156)) (.spT (.spC (.spT (.lf 15269952 15269952) (.lf 16507314 16657464)) (.spT (.lf 15264744 15264744) (.lf 16507314 16657464))) (.lf 21943106 21943106))) (.spC (.spT (.lf 27302428 27302428) (.lf 29789517 30085925)) (.spT (.lf 27283714 27283714) (.lf 29774978 30056848))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15259565 15259565) (.lf 16491217 16644303)) (.spT (.lf 15254413 15254413) (.lf 16491217 16644303))) (.lf 21928217 21928217)) (.spT (.spC (.spT (.lf 15249290 15249290) (.lf 16491213 16638853)) (.spT (.lf 15244194 15244194) (.lf 16483165 16630804))) (.lf 21913489 21913489))) (.spC (.spT (.lf 27265202 27265202) (.lf 29760468 30044862)) (.spT (.lf 27246890 27246890) (.lf 29731420 30015813)))) (.spT (.spC (.spT (.spC (.spT (.lf 15239127 15239127) (.lf 16475112 16622835)) (.spT (.lf 15234087 15234087) (.lf 16475112 16622835))) (.lf 21898922 21898922)) (.spT (.spC (.spT (.lf 15229075 15229075) (.lf 16467072 16613513)) (.spT (.lf 15224090 15224090) (.lf 16467072 16613513))) (.lf 21884515 21884515))) (.spC (.spT (.lf 27228778 27228778) (.lf 29716895 29986694)) (.spT (.lf 27210864 27210864) (.lf 29702392 29972191)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15219133 15219133) (.lf 16461569 16605551)) (.spT (.lf 15214204 15214204) (.lf 16453527 16597509))) (.lf 21870266 21870266)) (.spT (.spC (.spT (.lf 15209302 15209302) (.lf 16450955 16589486)) (.spT (.lf 15204428 15204428) (.lf 16442926 16581457))) (.lf 21856176 21856176))) (.spC (.spT (.lf 27193147 27193147) (.lf 29687818 29957605)) (.spT (.lf 27175628 27175628) (.lf 29658840 29928627)))) (.spT (.spC (.spT (.spC (.spT (.lf 15199581 15199581) (.lf 16442934 16578954)) (.spT (.lf 15194761 15194761) (.lf 16434909 16570929))) (.lf 21842243 21842243)) (.spT (.spC (.spT (.lf 15189969 15189969) (.lf 16426885 16570938)) (.spT (.lf 15185204 15185204) (.lf 16426885 16562917))) (.lf 21828468 21828468))) (.spC (.spT (.lf 27158304 27158304) (.lf 29644379 29916699)) (.spT (.lf 27141176 27141176) (.lf 29629904 29887749))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15180466 15180466) (.lf 16410851 16552412)) (.spT (.lf 15175755 15175755) (.lf 16418864 16552412))) (.lf 21814849 21814849)) (.spT (.spC (.spT (.lf 15171071 15171071) (.lf 16410847 16544409)) (.spT (.lf 15166415 15166415) (.lf 16410847 16544409))) (.lf 21801385 21801385))) (.spC (.spT (.lf 27124242 27124242) (.lf 29615437 29873212)) (.spT (.lf 27107501 27107501) (.lf 29600983 29858758)))) (.spT (.spC (.spT (.spC (.spT (.lf 15161785 15161785) (.lf 16402837 16536460)) (.spT (.lf 15157182 15157182) (.lf 16394832 16528455))) (.lf 21788076 21788076)) (.spT (.spC (.spT (.lf 15152606 15152606) (.lf 16394828 16527171)) (.spT (.lf 15148056 15148056) (.lf 16386827 16519170))) (.lf 21774922 21774922))) (.spC (.spT (.lf 27090954 27090954) (.lf 29586530 29832386)) (.spT (.lf 27074598 27074598) (.lf 29557651 29817946)))))) = true) :=
  ⟨c4_B0d_sub_178, c4_B0d_sub_179, c4_B0d_sub_180, c4_B0d_bot_s2_1, c4_B0d_sub_182, c4_B0d_sub_183, c4_B0d_sub_184, c4_B0d_sub_185⟩
