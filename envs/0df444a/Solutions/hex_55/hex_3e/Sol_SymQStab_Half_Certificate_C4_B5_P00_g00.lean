-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:00.738112+00:00
-- url     : https://prove2.me/submissions/e392e216-12ce-4bae-bf91-0690cf46d0f8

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

theorem c4_B5_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_1_p0 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 15261149 24124020) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p1 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 14625190 23103832) (.spC (.lf 14339542 22703924) (.spC (.lf 14227514 22486870) (.spC (.spT (.lf 13804268 13804268) (.lf 14199618 22431131)) (.spT (.lf 13721933 13721933) (.lf 14130419 22334253)))))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p2 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13641061 13641061) (.lf 14075707 22230668)) (.spT (.lf 13561614 13561614) (.lf 14007179 22134729))) (.spC (.spT (.lf 13483555 13483555) (.lf 13952569 22039163)) (.spT (.lf 13406848 13406848) (.lf 13898173 21957569)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p3 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13331457 13331457) (.lf 13844090 21863161)) (.spT (.lf 13257350 13257350) (.lf 13776624 21768708))) (.spC (.spT (.lf 13184494 13184494) (.lf 13723122 21675002)) (.spT (.lf 13112856 13112856) (.lf 13669621 21594750)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p4 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13042408 13042408) (.lf 13616796 21502251)) (.spT (.lf 12973120 12973120) (.lf 13563761 21422698))) (.spC (.spT (.lf 12904962 12904962) (.lf 13510829 21343352)) (.spT (.lf 12837909 12837909) (.lf 13458206 21264418)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p5 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12771933 12771933) (.lf 13405582 21172209)) (.spT (.lf 12707008 12707008) (.lf 13353318 21093814))) (.spC (.spT (.lf 12643109 12643109) (.lf 13301157 21015572)) (.spT (.lf 9739475 15355733) (.lf 13262264 20950751)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p6 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 29438611 46657774) (.spC (.lf 28288666 44817860) (.spC (.lf 27846655 44099594) (.spC (.lf 27629103 43773266) (.lf 27629103 43773266))))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p7 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 50622878 80643048) (.spC (.lf 49436404 78863337) (.spC (.lf 49050182 78090893) (.spC (.lf 48858580 77803490) (.lf 48858580 77803490))))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p8 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 92748665 149142691) (.spC (.lf 91661767 147331193) (.spC (.lf 91124686 146615086) (.lf 91124686 146615086)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p9 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 175916201 288407602) (.spC (.lf 174885442 286689670) (.lf 174885442 286689670))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p10 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 338264627 575778980) (.lf 338264627 575778980)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p11 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 645031575 1178263499) (.lf 645031575 1178263499)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_1_p12 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1186049965 2434615008) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_1 :
    evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 15261149 24124020) (.spC (.spC (.lf 14625190 23103832) (.spC (.lf 14339542 22703924) (.spC (.lf 14227514 22486870) (.spC (.spT (.lf 13804268 13804268) (.lf 14199618 22431131)) (.spT (.lf 13721933 13721933) (.lf 14130419 22334253)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13641061 13641061) (.lf 14075707 22230668)) (.spT (.lf 13561614 13561614) (.lf 14007179 22134729))) (.spC (.spT (.lf 13483555 13483555) (.lf 13952569 22039163)) (.spT (.lf 13406848 13406848) (.lf 13898173 21957569)))) (.spC (.spC (.spT (.lf 13331457 13331457) (.lf 13844090 21863161)) (.spT (.lf 13257350 13257350) (.lf 13776624 21768708))) (.spC (.spT (.lf 13184494 13184494) (.lf 13723122 21675002)) (.spT (.lf 13112856 13112856) (.lf 13669621 21594750))))) (.spC (.spC (.spC (.spT (.lf 13042408 13042408) (.lf 13616796 21502251)) (.spT (.lf 12973120 12973120) (.lf 13563761 21422698))) (.spC (.spT (.lf 12904962 12904962) (.lf 13510829 21343352)) (.spT (.lf 12837909 12837909) (.lf 13458206 21264418)))) (.spC (.spC (.spT (.lf 12771933 12771933) (.lf 13405582 21172209)) (.spT (.lf 12707008 12707008) (.lf 13353318 21093814))) (.spC (.spT (.lf 12643109 12643109) (.lf 13301157 21015572)) (.spT (.lf 9739475 15355733) (.lf 13262264 20950751)))))))) (.spC (.lf 29438611 46657774) (.spC (.lf 28288666 44817860) (.spC (.lf 27846655 44099594) (.spC (.lf 27629103 43773266) (.lf 27629103 43773266)))))) (.spC (.lf 50622878 80643048) (.spC (.lf 49436404 78863337) (.spC (.lf 49050182 78090893) (.spC (.lf 48858580 77803490) (.lf 48858580 77803490)))))) (.spC (.lf 92748665 149142691) (.spC (.lf 91661767 147331193) (.spC (.lf 91124686 146615086) (.lf 91124686 146615086))))) (.spC (.lf 175916201 288407602) (.spC (.lf 174885442 286689670) (.lf 174885442 286689670)))) (.spC (.lf 338264627 575778980) (.lf 338264627 575778980))) (.spC (.lf 645031575 1178263499) (.lf 645031575 1178263499))) (.lf 1186049965 2434615008)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B5_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B5_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B5_sub_1_p2 c4_B5_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B5_sub_1_p4 c4_B5_sub_1_p5)))) c4_B5_sub_1_p6) c4_B5_sub_1_p7) c4_B5_sub_1_p8) c4_B5_sub_1_p9) c4_B5_sub_1_p10) c4_B5_sub_1_p11) c4_B5_sub_1_p12)

theorem c4_B5_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_3_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15781193 24850841) (.lf 19238025 30411833)) (.spT (.lf 15553262 24531095) (.lf 19050885 30112409))) (.spC (.spT (.lf 15358379 24204164) (.lf 18902621 29815880)) (.spT (.lf 15143567 23898309) (.lf 18728276 29531423)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15019342 23664435) (.lf 18574645 29251340)) (.spT (.lf 14815928 23370395) (.lf 18412027 28980310))) (.spC (.spT (.lf 14701185 23092520) (.lf 18269434 28730353)) (.spT (.lf 14572353 22892879) (.lf 18109332 28481305)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p2 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14402451 22615269) (.lf 17985500 28235737)) (.spT (.lf 14290479 22414265) (.lf 17845671 27991037))) (.spC (.spT (.lf 14110287 22163064) (.lf 17707027 27765678)) (.spT (.lf 14014112 21908415) (.lf 17586337 27541538)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p3 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13905774 21714612) (.lf 17450382 27304188)) (.spT (.lf 13743383 21481271) (.lf 17331557 27100487))) (.spC (.spT (.lf 13582285 21249696) (.lf 17213193 26897775)) (.spT (.lf 13503011 21081729) (.lf 17112727 26696842)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p4 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13408054 20939718) (.lf 16992385 26515344)) (.spT (.lf 13329797 20773906) (.lf 16893208 26316989))) (.spC (.spT (.lf 13238953 20499934) (.lf 16778078 26136320)) (.spT (.lf 13096451 20353156) (.lf 16680057 25956613)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p5 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13007248 20163787) (.lf 16566446 25793790)) (.spT (.lf 12866848 20019098) (.lf 16469566 25616177))) (.spC (.spT (.lf 12804216 19885817) (.lf 16389397 25455651)) (.spT (.lf 12685151 19684652) (.lf 16277687 25280107)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p6 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12593230 19555588) (.lf 16200337 25124454)) (.spT (.lf 12519658 19383240) (.lf 16105690 24982484))) (.spC (.spT (.lf 12396216 19206789) (.lf 16027431 24841433)) (.spT (.lf 12329764 19072971) (.lf 15941514 24677410)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_3_p7 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12275190 18965001) (.lf 15870953 24544633)) (.spT (.lf 12203475 18843062) (.lf 15778231 24390096))) (.spC (.spT (.lf 12021302 18624340) (.lf 15701293 24266992)) (.spT (.lf 12023810 18514215) (.lf 15624850 24129396)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_3 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15781193 24850841) (.lf 19238025 30411833)) (.spT (.lf 15553262 24531095) (.lf 19050885 30112409))) (.spC (.spT (.lf 15358379 24204164) (.lf 18902621 29815880)) (.spT (.lf 15143567 23898309) (.lf 18728276 29531423)))) (.spC (.spC (.spT (.lf 15019342 23664435) (.lf 18574645 29251340)) (.spT (.lf 14815928 23370395) (.lf 18412027 28980310))) (.spC (.spT (.lf 14701185 23092520) (.lf 18269434 28730353)) (.spT (.lf 14572353 22892879) (.lf 18109332 28481305))))) (.spC (.spC (.spC (.spT (.lf 14402451 22615269) (.lf 17985500 28235737)) (.spT (.lf 14290479 22414265) (.lf 17845671 27991037))) (.spC (.spT (.lf 14110287 22163064) (.lf 17707027 27765678)) (.spT (.lf 14014112 21908415) (.lf 17586337 27541538)))) (.spC (.spC (.spT (.lf 13905774 21714612) (.lf 17450382 27304188)) (.spT (.lf 13743383 21481271) (.lf 17331557 27100487))) (.spC (.spT (.lf 13582285 21249696) (.lf 17213193 26897775)) (.spT (.lf 13503011 21081729) (.lf 17112727 26696842)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13408054 20939718) (.lf 16992385 26515344)) (.spT (.lf 13329797 20773906) (.lf 16893208 26316989))) (.spC (.spT (.lf 13238953 20499934) (.lf 16778078 26136320)) (.spT (.lf 13096451 20353156) (.lf 16680057 25956613)))) (.spC (.spC (.spT (.lf 13007248 20163787) (.lf 16566446 25793790)) (.spT (.lf 12866848 20019098) (.lf 16469566 25616177))) (.spC (.spT (.lf 12804216 19885817) (.lf 16389397 25455651)) (.spT (.lf 12685151 19684652) (.lf 16277687 25280107))))) (.spC (.spC (.spC (.spT (.lf 12593230 19555588) (.lf 16200337 25124454)) (.spT (.lf 12519658 19383240) (.lf 16105690 24982484))) (.spC (.spT (.lf 12396216 19206789) (.lf 16027431 24841433)) (.spT (.lf 12329764 19072971) (.lf 15941514 24677410)))) (.spC (.spC (.spT (.lf 12275190 18965001) (.lf 15870953 24544633)) (.spT (.lf 12203475 18843062) (.lf 15778231 24390096))) (.spC (.spT (.lf 12021302 18624340) (.lf 15701293 24266992)) (.spT (.lf 12023810 18514215) (.lf 15624850 24129396))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B5_sub_3_p0 c4_B5_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B5_sub_3_p2 c4_B5_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B5_sub_3_p4 c4_B5_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B5_sub_3_p6 c4_B5_sub_3_p7)))

private theorem c4_B5_sub_4_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 11913311 18412579) (.lf 11913311 18412579)) (.lf 15560243 24004541)) (.spT (.spC (.lf 11855310 18242957) (.lf 11855310 18242957)) (.lf 15484487 23868181))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 11737232 18149568) (.lf 11760156 18103720)) (.lf 15408878 23747325)) (.spT (.spC (.lf 11685803 17994139) (.spT (.lf 12630756 12630756) (.lf 11691509 17988433))) (.lf 15341361 23627295))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p2 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12582400 12582400) (.lf 11657437 17927712)) (.spT (.lf 12534544 12534544) (.lf 11623351 17865221))) (.lf 15274290 23507836)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p3 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12487179 12487179) (.lf 11583667 17807541)) (.spT (.lf 12440298 12440298) (.lf 11544094 17751008))) (.lf 15199854 23388738)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p4 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12393894 12393894) (.lf 11510427 17685505)) (.spT (.lf 12347959 12347959) (.lf 11476639 17629191))) (.lf 15140696 23270334)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p5 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12302486 12302486) (.lf 11451399 17575903)) (.spT (.lf 12257468 12257468) (.lf 11417915 17525678))) (.lf 15081668 23167035)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p6 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12212899 12212899) (.lf 11384945 17462689)) (.spT (.lf 12168771 12168771) (.lf 11351623 17407152))) (.lf 15008775 23050558)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p7 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12125079 12125079) (.lf 11316848 17358364)) (.spT (.lf 12081816 12081816) (.lf 11289260 17308705))) (.lf 14950261 22948159)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p8 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12038975 12038975) (.lf 11249081 17247295)) (.spT (.lf 11996550 11996550) (.lf 11221671 17197957))) (.lf 14891975 22846102)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p9 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11954536 11954536) (.lf 11194304 17142085)) (.spT (.lf 11912926 11912926) (.lf 11161540 17092939))) (.lf 14833917 22729985)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p10 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11871715 11871715) (.lf 11128901 17040958)) (.spT (.lf 11830897 11830897) (.lf 11101704 16992003))) (.lf 14776081 22628828)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p11 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11790466 11790466) (.lf 11067603 16940427)) (.spT (.lf 11750416 11750416) (.lf 11045986 16891790))) (.lf 14718474 22542418)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p12 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11710744 11710744) (.lf 11017295 16845601)) (.spT (.lf 11671442 11671442) (.lf 10985081 16797280))) (.lf 14661092 22441943)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_4_p13 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11632506 11632506) (.lf 10958314 16745878)) (.spT (.lf 11593931 11593931) (.lf 10931547 16703051))) (.lf 14618223 22341916)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_4 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 11913311 18412579) (.lf 11913311 18412579)) (.lf 15560243 24004541)) (.spT (.spC (.lf 11855310 18242957) (.lf 11855310 18242957)) (.lf 15484487 23868181))) (.spC (.spT (.spC (.lf 11737232 18149568) (.lf 11760156 18103720)) (.lf 15408878 23747325)) (.spT (.spC (.lf 11685803 17994139) (.spT (.lf 12630756 12630756) (.lf 11691509 17988433))) (.lf 15341361 23627295)))) (.spC (.spC (.spT (.spC (.spT (.lf 12582400 12582400) (.lf 11657437 17927712)) (.spT (.lf 12534544 12534544) (.lf 11623351 17865221))) (.lf 15274290 23507836)) (.spT (.spC (.spT (.lf 12487179 12487179) (.lf 11583667 17807541)) (.spT (.lf 12440298 12440298) (.lf 11544094 17751008))) (.lf 15199854 23388738))) (.spC (.spT (.spC (.spT (.lf 12393894 12393894) (.lf 11510427 17685505)) (.spT (.lf 12347959 12347959) (.lf 11476639 17629191))) (.lf 15140696 23270334)) (.spT (.spC (.spT (.lf 12302486 12302486) (.lf 11451399 17575903)) (.spT (.lf 12257468 12257468) (.lf 11417915 17525678))) (.lf 15081668 23167035))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12212899 12212899) (.lf 11384945 17462689)) (.spT (.lf 12168771 12168771) (.lf 11351623 17407152))) (.lf 15008775 23050558)) (.spT (.spC (.spT (.lf 12125079 12125079) (.lf 11316848 17358364)) (.spT (.lf 12081816 12081816) (.lf 11289260 17308705))) (.lf 14950261 22948159))) (.spC (.spT (.spC (.spT (.lf 12038975 12038975) (.lf 11249081 17247295)) (.spT (.lf 11996550 11996550) (.lf 11221671 17197957))) (.lf 14891975 22846102)) (.spT (.spC (.spT (.lf 11954536 11954536) (.lf 11194304 17142085)) (.spT (.lf 11912926 11912926) (.lf 11161540 17092939))) (.lf 14833917 22729985)))) (.spC (.spC (.spT (.spC (.spT (.lf 11871715 11871715) (.lf 11128901 17040958)) (.spT (.lf 11830897 11830897) (.lf 11101704 16992003))) (.lf 14776081 22628828)) (.spT (.spC (.spT (.lf 11790466 11790466) (.lf 11067603 16940427)) (.spT (.lf 11750416 11750416) (.lf 11045986 16891790))) (.lf 14718474 22542418))) (.spC (.spT (.spC (.spT (.lf 11710744 11710744) (.lf 11017295 16845601)) (.spT (.lf 11671442 11671442) (.lf 10985081 16797280))) (.lf 14661092 22441943)) (.spT (.spC (.spT (.lf 11632506 11632506) (.lf 10958314 16745878)) (.spT (.lf 11593931 11593931) (.lf 10931547 16703051))) (.lf 14618223 22341916)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p0 c4_B5_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p2 c4_B5_sub_4_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p4 c4_B5_sub_4_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p6 c4_B5_sub_4_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p8 c4_B5_sub_4_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p10 c4_B5_sub_4_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B5_sub_4_p12 c4_B5_sub_4_p13))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B5_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 15261149 24124020) (.spC (.spC (.lf 14625190 23103832) (.spC (.lf 14339542 22703924) (.spC (.lf 14227514 22486870) (.spC (.spT (.lf 13804268 13804268) (.lf 14199618 22431131)) (.spT (.lf 13721933 13721933) (.lf 14130419 22334253)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13641061 13641061) (.lf 14075707 22230668)) (.spT (.lf 13561614 13561614) (.lf 14007179 22134729))) (.spC (.spT (.lf 13483555 13483555) (.lf 13952569 22039163)) (.spT (.lf 13406848 13406848) (.lf 13898173 21957569)))) (.spC (.spC (.spT (.lf 13331457 13331457) (.lf 13844090 21863161)) (.spT (.lf 13257350 13257350) (.lf 13776624 21768708))) (.spC (.spT (.lf 13184494 13184494) (.lf 13723122 21675002)) (.spT (.lf 13112856 13112856) (.lf 13669621 21594750))))) (.spC (.spC (.spC (.spT (.lf 13042408 13042408) (.lf 13616796 21502251)) (.spT (.lf 12973120 12973120) (.lf 13563761 21422698))) (.spC (.spT (.lf 12904962 12904962) (.lf 13510829 21343352)) (.spT (.lf 12837909 12837909) (.lf 13458206 21264418)))) (.spC (.spC (.spT (.lf 12771933 12771933) (.lf 13405582 21172209)) (.spT (.lf 12707008 12707008) (.lf 13353318 21093814))) (.spC (.spT (.lf 12643109 12643109) (.lf 13301157 21015572)) (.spT (.lf 9739475 15355733) (.lf 13262264 20950751)))))))) (.spC (.lf 29438611 46657774) (.spC (.lf 28288666 44817860) (.spC (.lf 27846655 44099594) (.spC (.lf 27629103 43773266) (.lf 27629103 43773266)))))) (.spC (.lf 50622878 80643048) (.spC (.lf 49436404 78863337) (.spC (.lf 49050182 78090893) (.spC (.lf 48858580 77803490) (.lf 48858580 77803490)))))) (.spC (.lf 92748665 149142691) (.spC (.lf 91661767 147331193) (.spC (.lf 91124686 146615086) (.lf 91124686 146615086))))) (.spC (.lf 175916201 288407602) (.spC (.lf 174885442 286689670) (.lf 174885442 286689670)))) (.spC (.lf 338264627 575778980) (.lf 338264627 575778980))) (.spC (.lf 645031575 1178263499) (.lf 645031575 1178263499))) (.lf 1186049965 2434615008)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15781193 24850841) (.lf 19238025 30411833)) (.spT (.lf 15553262 24531095) (.lf 19050885 30112409))) (.spC (.spT (.lf 15358379 24204164) (.lf 18902621 29815880)) (.spT (.lf 15143567 23898309) (.lf 18728276 29531423)))) (.spC (.spC (.spT (.lf 15019342 23664435) (.lf 18574645 29251340)) (.spT (.lf 14815928 23370395) (.lf 18412027 28980310))) (.spC (.spT (.lf 14701185 23092520) (.lf 18269434 28730353)) (.spT (.lf 14572353 22892879) (.lf 18109332 28481305))))) (.spC (.spC (.spC (.spT (.lf 14402451 22615269) (.lf 17985500 28235737)) (.spT (.lf 14290479 22414265) (.lf 17845671 27991037))) (.spC (.spT (.lf 14110287 22163064) (.lf 17707027 27765678)) (.spT (.lf 14014112 21908415) (.lf 17586337 27541538)))) (.spC (.spC (.spT (.lf 13905774 21714612) (.lf 17450382 27304188)) (.spT (.lf 13743383 21481271) (.lf 17331557 27100487))) (.spC (.spT (.lf 13582285 21249696) (.lf 17213193 26897775)) (.spT (.lf 13503011 21081729) (.lf 17112727 26696842)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13408054 20939718) (.lf 16992385 26515344)) (.spT (.lf 13329797 20773906) (.lf 16893208 26316989))) (.spC (.spT (.lf 13238953 20499934) (.lf 16778078 26136320)) (.spT (.lf 13096451 20353156) (.lf 16680057 25956613)))) (.spC (.spC (.spT (.lf 13007248 20163787) (.lf 16566446 25793790)) (.spT (.lf 12866848 20019098) (.lf 16469566 25616177))) (.spC (.spT (.lf 12804216 19885817) (.lf 16389397 25455651)) (.spT (.lf 12685151 19684652) (.lf 16277687 25280107))))) (.spC (.spC (.spC (.spT (.lf 12593230 19555588) (.lf 16200337 25124454)) (.spT (.lf 12519658 19383240) (.lf 16105690 24982484))) (.spC (.spT (.lf 12396216 19206789) (.lf 16027431 24841433)) (.spT (.lf 12329764 19072971) (.lf 15941514 24677410)))) (.spC (.spC (.spT (.lf 12275190 18965001) (.lf 15870953 24544633)) (.spT (.lf 12203475 18843062) (.lf 15778231 24390096))) (.spC (.spT (.lf 12021302 18624340) (.lf 15701293 24266992)) (.spT (.lf 12023810 18514215) (.lf 15624850 24129396))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 11913311 18412579) (.lf 11913311 18412579)) (.lf 15560243 24004541)) (.spT (.spC (.lf 11855310 18242957) (.lf 11855310 18242957)) (.lf 15484487 23868181))) (.spC (.spT (.spC (.lf 11737232 18149568) (.lf 11760156 18103720)) (.lf 15408878 23747325)) (.spT (.spC (.lf 11685803 17994139) (.spT (.lf 12630756 12630756) (.lf 11691509 17988433))) (.lf 15341361 23627295)))) (.spC (.spC (.spT (.spC (.spT (.lf 12582400 12582400) (.lf 11657437 17927712)) (.spT (.lf 12534544 12534544) (.lf 11623351 17865221))) (.lf 15274290 23507836)) (.spT (.spC (.spT (.lf 12487179 12487179) (.lf 11583667 17807541)) (.spT (.lf 12440298 12440298) (.lf 11544094 17751008))) (.lf 15199854 23388738))) (.spC (.spT (.spC (.spT (.lf 12393894 12393894) (.lf 11510427 17685505)) (.spT (.lf 12347959 12347959) (.lf 11476639 17629191))) (.lf 15140696 23270334)) (.spT (.spC (.spT (.lf 12302486 12302486) (.lf 11451399 17575903)) (.spT (.lf 12257468 12257468) (.lf 11417915 17525678))) (.lf 15081668 23167035))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12212899 12212899) (.lf 11384945 17462689)) (.spT (.lf 12168771 12168771) (.lf 11351623 17407152))) (.lf 15008775 23050558)) (.spT (.spC (.spT (.lf 12125079 12125079) (.lf 11316848 17358364)) (.spT (.lf 12081816 12081816) (.lf 11289260 17308705))) (.lf 14950261 22948159))) (.spC (.spT (.spC (.spT (.lf 12038975 12038975) (.lf 11249081 17247295)) (.spT (.lf 11996550 11996550) (.lf 11221671 17197957))) (.lf 14891975 22846102)) (.spT (.spC (.spT (.lf 11954536 11954536) (.lf 11194304 17142085)) (.spT (.lf 11912926 11912926) (.lf 11161540 17092939))) (.lf 14833917 22729985)))) (.spC (.spC (.spT (.spC (.spT (.lf 11871715 11871715) (.lf 11128901 17040958)) (.spT (.lf 11830897 11830897) (.lf 11101704 16992003))) (.lf 14776081 22628828)) (.spT (.spC (.spT (.lf 11790466 11790466) (.lf 11067603 16940427)) (.spT (.lf 11750416 11750416) (.lf 11045986 16891790))) (.lf 14718474 22542418))) (.spC (.spT (.spC (.spT (.lf 11710744 11710744) (.lf 11017295 16845601)) (.spT (.lf 11671442 11671442) (.lf 10985081 16797280))) (.lf 14661092 22441943)) (.spT (.spC (.spT (.lf 11632506 11632506) (.lf 10958314 16745878)) (.spT (.lf 11593931 11593931) (.lf 10931547 16703051))) (.lf 14618223 22341916)))))) = true) :=
  ⟨c4_B5_bot_s0_0, c4_B5_sub_1, c4_B5_bot_s0_1, c4_B5_sub_3, c4_B5_sub_4⟩
