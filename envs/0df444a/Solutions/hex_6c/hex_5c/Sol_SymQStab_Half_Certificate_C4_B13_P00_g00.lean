-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:47.6915+00:00
-- url     : https://prove2.me/submissions/89a4b9cb-5907-42b9-9ee8-7867507b4b12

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

theorem c4_B13_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B13_sub_1_p0 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 10855319 29823991) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p1 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 10402959 28597269) (.spC (.lf 10240413 28068994) (.spC (.lf 10120408 27788982) (.spC (.spT (.lf 14612869 14612869) (.lf 10100564 27739296)) (.spT (.lf 14525711 14525711) (.lf 10061186 27611316)))))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p2 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14440102 14440102) (.lf 10012484 27486524)) (.spT (.lf 14356001 14356001) (.lf 9963690 27369419))) (.spC (.spT (.lf 14273370 14273370) (.lf 9924750 27252655)) (.spT (.lf 14192169 14192169) (.lf 9876431 27136689)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p3 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14112363 14112363) (.lf 9838185 27021464)) (.spT (.lf 14033915 14033915) (.lf 9799830 26915986))) (.spC (.spT (.lf 13956790 13956790) (.lf 9761624 26801330)) (.spT (.lf 13880957 13880957) (.lf 9723567 26687159)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p4 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13806382 13806382) (.lf 9685637 26592551)) (.spT (.lf 13733035 13733035) (.lf 9647876 26488709))) (.spC (.spT (.lf 13660885 13660885) (.lf 9610262 26385271)) (.spT (.lf 13589904 13589904) (.lf 9572795 26282237)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p5 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13520063 13520063) (.lf 9535472 26188928)) (.spT (.lf 13451335 13451335) (.lf 9498297 26086695))) (.spC (.spT (.lf 13383694 13383694) (.lf 9470488 25984861)) (.spT (.lf 6780401 18817445) (.lf 9433601 25892646)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p6 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 20953077 57665395) (.spC (.lf 20134597 55373653) (.spC (.lf 19819994 54508494) (.spC (.lf 19665151 54082674) (.lf 19665151 54082674))))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p7 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 36065689 99554913) (.spC (.lf 35220400 97300807) (.spC (.lf 34945240 96406539) (.lf 34945240 96406539)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p8 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 66205260 183910452) (.spC (.lf 65429417 181712231) (.spC (.lf 65046041 180817688) (.lf 65046041 180817688)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p9 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 126022102 354609200) (.spC (.lf 125283691 352393967) (.lf 125283691 352393967))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p10 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 243942688 702592363) (.lf 243942688 702592363)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p11 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 470619978 1410935337) (.lf 470619978 1410935337)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_1_p12 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 885116985 2769322406) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_1 :
    evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 10855319 29823991) (.spC (.spC (.lf 10402959 28597269) (.spC (.lf 10240413 28068994) (.spC (.lf 10120408 27788982) (.spC (.spT (.lf 14612869 14612869) (.lf 10100564 27739296)) (.spT (.lf 14525711 14525711) (.lf 10061186 27611316)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14440102 14440102) (.lf 10012484 27486524)) (.spT (.lf 14356001 14356001) (.lf 9963690 27369419))) (.spC (.spT (.lf 14273370 14273370) (.lf 9924750 27252655)) (.spT (.lf 14192169 14192169) (.lf 9876431 27136689)))) (.spC (.spC (.spT (.lf 14112363 14112363) (.lf 9838185 27021464)) (.spT (.lf 14033915 14033915) (.lf 9799830 26915986))) (.spC (.spT (.lf 13956790 13956790) (.lf 9761624 26801330)) (.spT (.lf 13880957 13880957) (.lf 9723567 26687159))))) (.spC (.spC (.spC (.spT (.lf 13806382 13806382) (.lf 9685637 26592551)) (.spT (.lf 13733035 13733035) (.lf 9647876 26488709))) (.spC (.spT (.lf 13660885 13660885) (.lf 9610262 26385271)) (.spT (.lf 13589904 13589904) (.lf 9572795 26282237)))) (.spC (.spC (.spT (.lf 13520063 13520063) (.lf 9535472 26188928)) (.spT (.lf 13451335 13451335) (.lf 9498297 26086695))) (.spC (.spT (.lf 13383694 13383694) (.lf 9470488 25984861)) (.spT (.lf 6780401 18817445) (.lf 9433601 25892646)))))))) (.spC (.lf 20953077 57665395) (.spC (.lf 20134597 55373653) (.spC (.lf 19819994 54508494) (.spC (.lf 19665151 54082674) (.lf 19665151 54082674)))))) (.spC (.lf 36065689 99554913) (.spC (.lf 35220400 97300807) (.spC (.lf 34945240 96406539) (.lf 34945240 96406539))))) (.spC (.lf 66205260 183910452) (.spC (.lf 65429417 181712231) (.spC (.lf 65046041 180817688) (.lf 65046041 180817688))))) (.spC (.lf 126022102 354609200) (.spC (.lf 125283691 352393967) (.lf 125283691 352393967)))) (.spC (.lf 243942688 702592363) (.lf 243942688 702592363))) (.spC (.lf 470619978 1410935337) (.lf 470619978 1410935337))) (.lf 885116985 2769322406)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B13_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B13_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B13_sub_1_p2 c4_B13_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B13_sub_1_p4 c4_B13_sub_1_p5)))) c4_B13_sub_1_p6) c4_B13_sub_1_p7) c4_B13_sub_1_p8) c4_B13_sub_1_p9) c4_B13_sub_1_p10) c4_B13_sub_1_p11) c4_B13_sub_1_p12)

theorem c4_B13_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B13_sub_3_p0 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 13635126 37388536) (.lf 13635126 37388536)) (.spC (.lf 13397764 36623703) (.lf 13397764 36623703))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p1 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 13190021 35910197) (.lf 13138498 35729865)) (.spC (.lf 12985525 35232803) (.spT (.lf 10307419 28196335) (.lf 12934800 35067947)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p2 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10228657 27738476) (.lf 12835962 34758143)) (.spT (.lf 10168957 27479775) (.lf 12761044 34458471))) (.spC (.spT (.lf 10089627 27235999) (.lf 12661493 34160253)) (.spT (.lf 10020923 26987550) (.lf 12575276 33864654)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p3 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9953084 26765336) (.lf 12490145 33595884)) (.spT (.lf 9894992 26537904) (.lf 12417245 33328585))) (.spC (.spT (.lf 9817762 26107369) (.lf 12320329 33037554)) (.spT (.lf 9760348 25907734) (.lf 12248280 32797392)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p4 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9615212 25676755) (.lf 12185616 32531164)) (.spT (.lf 9634845 25493023) (.lf 12090786 32294090))) (.spC (.spT (.lf 9399731 25101768) (.lf 12031656 32057569)) (.spT (.lf 9353968 24913041) (.lf 11973079 31834978)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p5 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9298756 24719089) (.lf 11902408 31600169)) (.spT (.lf 9244483 24539265) (.lf 11832939 31380182))) (.spC (.spT (.lf 9190736 24372829) (.lf 11764143 31173973)) (.spT (.lf 9145947 24188118) (.lf 11706812 30956119)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p6 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9002900 23921799) (.lf 11640113 30742178)) (.spT (.lf 8959026 23671674) (.lf 11583387 30549311))) (.spC (.spT (.lf 8924021 23517742) (.lf 11538128 30368505)) (.spT (.lf 8871935 23361309) (.lf 11470785 30172088)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_3_p7 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8739583 23031709) (.lf 11414966 29987704)) (.spT (.lf 8696993 22876471) (.lf 11359337 29798567))) (.spC (.spT (.lf 8663086 22737384) (.lf 11315051 29632493)) (.spT (.lf 8620909 22594672) (.lf 11259963 29456211)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_3 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 13635126 37388536) (.lf 13635126 37388536)) (.spC (.lf 13397764 36623703) (.lf 13397764 36623703))) (.spC (.spC (.lf 13190021 35910197) (.lf 13138498 35729865)) (.spC (.lf 12985525 35232803) (.spT (.lf 10307419 28196335) (.lf 12934800 35067947))))) (.spC (.spC (.spC (.spT (.lf 10228657 27738476) (.lf 12835962 34758143)) (.spT (.lf 10168957 27479775) (.lf 12761044 34458471))) (.spC (.spT (.lf 10089627 27235999) (.lf 12661493 34160253)) (.spT (.lf 10020923 26987550) (.lf 12575276 33864654)))) (.spC (.spC (.spT (.lf 9953084 26765336) (.lf 12490145 33595884)) (.spT (.lf 9894992 26537904) (.lf 12417245 33328585))) (.spC (.spT (.lf 9817762 26107369) (.lf 12320329 33037554)) (.spT (.lf 9760348 25907734) (.lf 12248280 32797392)))))) (.spC (.spC (.spC (.spC (.spT (.lf 9615212 25676755) (.lf 12185616 32531164)) (.spT (.lf 9634845 25493023) (.lf 12090786 32294090))) (.spC (.spT (.lf 9399731 25101768) (.lf 12031656 32057569)) (.spT (.lf 9353968 24913041) (.lf 11973079 31834978)))) (.spC (.spC (.spT (.lf 9298756 24719089) (.lf 11902408 31600169)) (.spT (.lf 9244483 24539265) (.lf 11832939 31380182))) (.spC (.spT (.lf 9190736 24372829) (.lf 11764143 31173973)) (.spT (.lf 9145947 24188118) (.lf 11706812 30956119))))) (.spC (.spC (.spC (.spT (.lf 9002900 23921799) (.lf 11640113 30742178)) (.spT (.lf 8959026 23671674) (.lf 11583387 30549311))) (.spC (.spT (.lf 8924021 23517742) (.lf 11538128 30368505)) (.spT (.lf 8871935 23361309) (.lf 11470785 30172088)))) (.spC (.spC (.spT (.lf 8739583 23031709) (.lf 11414966 29987704)) (.spT (.lf 8696993 22876471) (.lf 11359337 29798567))) (.spC (.spT (.lf 8663086 22737384) (.lf 11315051 29632493)) (.spT (.lf 8620909 22594672) (.lf 11259963 29456211))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B13_sub_3_p0 c4_B13_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B13_sub_3_p2 c4_B13_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B13_sub_3_p4 c4_B13_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B13_sub_3_p6 c4_B13_sub_3_p7)))

private theorem c4_B13_sub_4_p0 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8582540 22457952) (.lf 11209848 29288953)) (.spT (.lf 8549080 22320697) (.lf 11166145 29125067))) (.spC (.spT (.lf 8507547 22104264) (.lf 11111898 28962389)) (.spT (.lf 8474379 21968547) (.lf 11068577 28799935)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p1 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8441290 21844441) (.lf 11025359 28649155)) (.spT (.lf 8314477 21630822) (.lf 10971681 28488122))) (.spC (.spT (.lf 8282062 21507844) (.lf 10928906 28338410)) (.spT (.lf 8249773 21395998) (.lf 10886298 28199935)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p2 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8217940 21190076) (.lf 10844292 28052479)) (.spT (.lf 8109437 20988265) (.lf 10812583 27915076))) (.spC (.spT (.lf 8077837 20878491) (.lf 10770449 27778310)) (.spT (.lf 8046344 20779421) (.lf 10728459 27652340)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p3 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8014866 20669785) (.lf 10686488 27515816)) (.spT (.lf 7983619 20571487) (.lf 10644825 27390828))) (.spC (.spT (.lf 7968041 20460170) (.lf 10624055 27266205)) (.spT (.lf 7936977 20362446) (.lf 10582635 27141947)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p4 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7905884 20256858) (.lf 10541178 27009800)) (.spT (.lf 7882744 20009558) (.lf 10510326 26906959))) (.spC (.spT (.lf 7859740 19906798) (.lf 10479654 26784071)) (.spT (.lf 7836736 19814462) (.lf 10448982 26671606)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p5 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7806004 19718383) (.lf 10408005 26548636)) (.spT (.lf 7783179 19636912) (.lf 10377572 26447194))) (.spC (.spT (.lf 7598717 19545433) (.lf 10347189 26335775)) (.spT (.lf 7576477 19454264) (.lf 10316904 26224732)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p6 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7555012 19214161) (.lf 10287676 26126193)) (.spT (.lf 7525558 19130812) (.lf 10247568 26015897))) (.spC (.spT (.lf 7510916 19044484) (.lf 10227631 25916173)) (.spT (.lf 7488955 18964892) (.lf 10197725 25816489)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_4_p7 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7474342 18888738) (.lf 10177827 25726965)) (.spT (.lf 7452466 18819386) (.lf 10148038 25637599))) (.spC (.spT (.lf 7430632 18730271) (.lf 10118308 25528509)) (.spT (.lf 7408884 18651453) (.lf 10088693 25429794)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_4 :
    evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 8582540 22457952) (.lf 11209848 29288953)) (.spT (.lf 8549080 22320697) (.lf 11166145 29125067))) (.spC (.spT (.lf 8507547 22104264) (.lf 11111898 28962389)) (.spT (.lf 8474379 21968547) (.lf 11068577 28799935)))) (.spC (.spC (.spT (.lf 8441290 21844441) (.lf 11025359 28649155)) (.spT (.lf 8314477 21630822) (.lf 10971681 28488122))) (.spC (.spT (.lf 8282062 21507844) (.lf 10928906 28338410)) (.spT (.lf 8249773 21395998) (.lf 10886298 28199935))))) (.spC (.spC (.spC (.spT (.lf 8217940 21190076) (.lf 10844292 28052479)) (.spT (.lf 8109437 20988265) (.lf 10812583 27915076))) (.spC (.spT (.lf 8077837 20878491) (.lf 10770449 27778310)) (.spT (.lf 8046344 20779421) (.lf 10728459 27652340)))) (.spC (.spC (.spT (.lf 8014866 20669785) (.lf 10686488 27515816)) (.spT (.lf 7983619 20571487) (.lf 10644825 27390828))) (.spC (.spT (.lf 7968041 20460170) (.lf 10624055 27266205)) (.spT (.lf 7936977 20362446) (.lf 10582635 27141947)))))) (.spC (.spC (.spC (.spC (.spT (.lf 7905884 20256858) (.lf 10541178 27009800)) (.spT (.lf 7882744 20009558) (.lf 10510326 26906959))) (.spC (.spT (.lf 7859740 19906798) (.lf 10479654 26784071)) (.spT (.lf 7836736 19814462) (.lf 10448982 26671606)))) (.spC (.spC (.spT (.lf 7806004 19718383) (.lf 10408005 26548636)) (.spT (.lf 7783179 19636912) (.lf 10377572 26447194))) (.spC (.spT (.lf 7598717 19545433) (.lf 10347189 26335775)) (.spT (.lf 7576477 19454264) (.lf 10316904 26224732))))) (.spC (.spC (.spC (.spT (.lf 7555012 19214161) (.lf 10287676 26126193)) (.spT (.lf 7525558 19130812) (.lf 10247568 26015897))) (.spC (.spT (.lf 7510916 19044484) (.lf 10227631 25916173)) (.spT (.lf 7488955 18964892) (.lf 10197725 25816489)))) (.spC (.spC (.spT (.lf 7474342 18888738) (.lf 10177827 25726965)) (.spT (.lf 7452466 18819386) (.lf 10148038 25637599))) (.spC (.spT (.lf 7430632 18730271) (.lf 10118308 25528509)) (.spT (.lf 7408884 18651453) (.lf 10088693 25429794))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B13_sub_4_p0 c4_B13_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B13_sub_4_p2 c4_B13_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B13_sub_4_p4 c4_B13_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B13_sub_4_p6 c4_B13_sub_4_p7)))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B13_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 10855319 29823991) (.spC (.spC (.lf 10402959 28597269) (.spC (.lf 10240413 28068994) (.spC (.lf 10120408 27788982) (.spC (.spT (.lf 14612869 14612869) (.lf 10100564 27739296)) (.spT (.lf 14525711 14525711) (.lf 10061186 27611316)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14440102 14440102) (.lf 10012484 27486524)) (.spT (.lf 14356001 14356001) (.lf 9963690 27369419))) (.spC (.spT (.lf 14273370 14273370) (.lf 9924750 27252655)) (.spT (.lf 14192169 14192169) (.lf 9876431 27136689)))) (.spC (.spC (.spT (.lf 14112363 14112363) (.lf 9838185 27021464)) (.spT (.lf 14033915 14033915) (.lf 9799830 26915986))) (.spC (.spT (.lf 13956790 13956790) (.lf 9761624 26801330)) (.spT (.lf 13880957 13880957) (.lf 9723567 26687159))))) (.spC (.spC (.spC (.spT (.lf 13806382 13806382) (.lf 9685637 26592551)) (.spT (.lf 13733035 13733035) (.lf 9647876 26488709))) (.spC (.spT (.lf 13660885 13660885) (.lf 9610262 26385271)) (.spT (.lf 13589904 13589904) (.lf 9572795 26282237)))) (.spC (.spC (.spT (.lf 13520063 13520063) (.lf 9535472 26188928)) (.spT (.lf 13451335 13451335) (.lf 9498297 26086695))) (.spC (.spT (.lf 13383694 13383694) (.lf 9470488 25984861)) (.spT (.lf 6780401 18817445) (.lf 9433601 25892646)))))))) (.spC (.lf 20953077 57665395) (.spC (.lf 20134597 55373653) (.spC (.lf 19819994 54508494) (.spC (.lf 19665151 54082674) (.lf 19665151 54082674)))))) (.spC (.lf 36065689 99554913) (.spC (.lf 35220400 97300807) (.spC (.lf 34945240 96406539) (.lf 34945240 96406539))))) (.spC (.lf 66205260 183910452) (.spC (.lf 65429417 181712231) (.spC (.lf 65046041 180817688) (.lf 65046041 180817688))))) (.spC (.lf 126022102 354609200) (.spC (.lf 125283691 352393967) (.lf 125283691 352393967)))) (.spC (.lf 243942688 702592363) (.lf 243942688 702592363))) (.spC (.lf 470619978 1410935337) (.lf 470619978 1410935337))) (.lf 885116985 2769322406)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 13635126 37388536) (.lf 13635126 37388536)) (.spC (.lf 13397764 36623703) (.lf 13397764 36623703))) (.spC (.spC (.lf 13190021 35910197) (.lf 13138498 35729865)) (.spC (.lf 12985525 35232803) (.spT (.lf 10307419 28196335) (.lf 12934800 35067947))))) (.spC (.spC (.spC (.spT (.lf 10228657 27738476) (.lf 12835962 34758143)) (.spT (.lf 10168957 27479775) (.lf 12761044 34458471))) (.spC (.spT (.lf 10089627 27235999) (.lf 12661493 34160253)) (.spT (.lf 10020923 26987550) (.lf 12575276 33864654)))) (.spC (.spC (.spT (.lf 9953084 26765336) (.lf 12490145 33595884)) (.spT (.lf 9894992 26537904) (.lf 12417245 33328585))) (.spC (.spT (.lf 9817762 26107369) (.lf 12320329 33037554)) (.spT (.lf 9760348 25907734) (.lf 12248280 32797392)))))) (.spC (.spC (.spC (.spC (.spT (.lf 9615212 25676755) (.lf 12185616 32531164)) (.spT (.lf 9634845 25493023) (.lf 12090786 32294090))) (.spC (.spT (.lf 9399731 25101768) (.lf 12031656 32057569)) (.spT (.lf 9353968 24913041) (.lf 11973079 31834978)))) (.spC (.spC (.spT (.lf 9298756 24719089) (.lf 11902408 31600169)) (.spT (.lf 9244483 24539265) (.lf 11832939 31380182))) (.spC (.spT (.lf 9190736 24372829) (.lf 11764143 31173973)) (.spT (.lf 9145947 24188118) (.lf 11706812 30956119))))) (.spC (.spC (.spC (.spT (.lf 9002900 23921799) (.lf 11640113 30742178)) (.spT (.lf 8959026 23671674) (.lf 11583387 30549311))) (.spC (.spT (.lf 8924021 23517742) (.lf 11538128 30368505)) (.spT (.lf 8871935 23361309) (.lf 11470785 30172088)))) (.spC (.spC (.spT (.lf 8739583 23031709) (.lf 11414966 29987704)) (.spT (.lf 8696993 22876471) (.lf 11359337 29798567))) (.spC (.spT (.lf 8663086 22737384) (.lf 11315051 29632493)) (.spT (.lf 8620909 22594672) (.lf 11259963 29456211))))))) = true) ∧
    (evalC4Tree fn4_B13_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 8582540 22457952) (.lf 11209848 29288953)) (.spT (.lf 8549080 22320697) (.lf 11166145 29125067))) (.spC (.spT (.lf 8507547 22104264) (.lf 11111898 28962389)) (.spT (.lf 8474379 21968547) (.lf 11068577 28799935)))) (.spC (.spC (.spT (.lf 8441290 21844441) (.lf 11025359 28649155)) (.spT (.lf 8314477 21630822) (.lf 10971681 28488122))) (.spC (.spT (.lf 8282062 21507844) (.lf 10928906 28338410)) (.spT (.lf 8249773 21395998) (.lf 10886298 28199935))))) (.spC (.spC (.spC (.spT (.lf 8217940 21190076) (.lf 10844292 28052479)) (.spT (.lf 8109437 20988265) (.lf 10812583 27915076))) (.spC (.spT (.lf 8077837 20878491) (.lf 10770449 27778310)) (.spT (.lf 8046344 20779421) (.lf 10728459 27652340)))) (.spC (.spC (.spT (.lf 8014866 20669785) (.lf 10686488 27515816)) (.spT (.lf 7983619 20571487) (.lf 10644825 27390828))) (.spC (.spT (.lf 7968041 20460170) (.lf 10624055 27266205)) (.spT (.lf 7936977 20362446) (.lf 10582635 27141947)))))) (.spC (.spC (.spC (.spC (.spT (.lf 7905884 20256858) (.lf 10541178 27009800)) (.spT (.lf 7882744 20009558) (.lf 10510326 26906959))) (.spC (.spT (.lf 7859740 19906798) (.lf 10479654 26784071)) (.spT (.lf 7836736 19814462) (.lf 10448982 26671606)))) (.spC (.spC (.spT (.lf 7806004 19718383) (.lf 10408005 26548636)) (.spT (.lf 7783179 19636912) (.lf 10377572 26447194))) (.spC (.spT (.lf 7598717 19545433) (.lf 10347189 26335775)) (.spT (.lf 7576477 19454264) (.lf 10316904 26224732))))) (.spC (.spC (.spC (.spT (.lf 7555012 19214161) (.lf 10287676 26126193)) (.spT (.lf 7525558 19130812) (.lf 10247568 26015897))) (.spC (.spT (.lf 7510916 19044484) (.lf 10227631 25916173)) (.spT (.lf 7488955 18964892) (.lf 10197725 25816489)))) (.spC (.spC (.spT (.lf 7474342 18888738) (.lf 10177827 25726965)) (.spT (.lf 7452466 18819386) (.lf 10148038 25637599))) (.spC (.spT (.lf 7430632 18730271) (.lf 10118308 25528509)) (.spT (.lf 7408884 18651453) (.lf 10088693 25429794))))))) = true) :=
  ⟨c4_B13_bot_s0_0, c4_B13_sub_1, c4_B13_bot_s0_1, c4_B13_sub_3, c4_B13_sub_4⟩
