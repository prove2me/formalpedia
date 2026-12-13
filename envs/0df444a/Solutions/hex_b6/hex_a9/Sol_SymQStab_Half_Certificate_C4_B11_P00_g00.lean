-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:46.47052+00:00
-- url     : https://prove2.me/submissions/f28c6b8c-5d9f-40cb-8245-a0da7c87ce8b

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

theorem c4_B11_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_1_p0 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 11326761 29169455) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p1 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 10854755 27981230) (.spC (.lf 10663949 27451213) (.spC (.lf 10559809 27180449) (.spC (.spT (.lf 14496055 14496055) (.lf 10539104 27138958)) (.spT (.lf 14409594 14409594) (.lf 10498015 27005421)))))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p2 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14324669 14324669) (.lf 10456946 26894289)) (.spT (.lf 14241241 14241241) (.lf 10405986 26771986))) (.spC (.spT (.lf 14159270 14159270) (.lf 10355225 26660251)) (.spT (.lf 14078718 14078718) (.lf 10314853 26549230)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p3 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13999550 13999550) (.lf 10275261 26439842)) (.spT (.lf 13921729 13921729) (.lf 10235202 26319664))) (.spC (.spT (.lf 13845221 13845221) (.lf 10185361 26219944)) (.spT (.lf 13769994 13769994) (.lf 10155551 26110637)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p4 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13696015 13696015) (.lf 10115628 26012603)) (.spT (.lf 13623255 13623255) (.lf 10066427 25904362))) (.spC (.spT (.lf 13551682 13551682) (.lf 10027124 25806057)) (.spT (.lf 13481268 13481268) (.lf 9987994 25708231)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p5 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13411985 13411985) (.lf 9949165 25611348)) (.spT (.lf 13343807 13343807) (.lf 9920045 25514283))) (.spC (.spT (.lf 13276706 13276706) (.lf 9881521 25417971)) (.spT (.lf 7228450 18559416) (.lf 9842996 25326476)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p6 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 21863061 56401211) (.spC (.lf 21009035 54180744) (.spC (.lf 20680769 53278012) (.spC (.lf 20519200 52914483) (.lf 20519200 52914483))))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p7 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 37633758 97408990) (.spC (.lf 36751716 95203887) (.spC (.lf 36464594 94306629) (.spC (.lf 36322154 93950529) (.lf 36322154 93950529))))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p8 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 69028106 179895189) (.spC (.lf 68219182 177738061) (.spC (.lf 67886081 176871997) (.lf 67886081 176871997)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p9 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 131544426 346906870) (.spC (.lf 130645196 344851488) (.lf 130645196 344851488))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p10 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 254289479 687695270) (.lf 254289479 687695270)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p11 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 490246642 1383146748) (.lf 490246642 1383146748)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_1_p12 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 920894975 2726213837) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_1 :
    evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 11326761 29169455) (.spC (.spC (.lf 10854755 27981230) (.spC (.lf 10663949 27451213) (.spC (.lf 10559809 27180449) (.spC (.spT (.lf 14496055 14496055) (.lf 10539104 27138958)) (.spT (.lf 14409594 14409594) (.lf 10498015 27005421)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14324669 14324669) (.lf 10456946 26894289)) (.spT (.lf 14241241 14241241) (.lf 10405986 26771986))) (.spC (.spT (.lf 14159270 14159270) (.lf 10355225 26660251)) (.spT (.lf 14078718 14078718) (.lf 10314853 26549230)))) (.spC (.spC (.spT (.lf 13999550 13999550) (.lf 10275261 26439842)) (.spT (.lf 13921729 13921729) (.lf 10235202 26319664))) (.spC (.spT (.lf 13845221 13845221) (.lf 10185361 26219944)) (.spT (.lf 13769994 13769994) (.lf 10155551 26110637))))) (.spC (.spC (.spC (.spT (.lf 13696015 13696015) (.lf 10115628 26012603)) (.spT (.lf 13623255 13623255) (.lf 10066427 25904362))) (.spC (.spT (.lf 13551682 13551682) (.lf 10027124 25806057)) (.spT (.lf 13481268 13481268) (.lf 9987994 25708231)))) (.spC (.spC (.spT (.lf 13411985 13411985) (.lf 9949165 25611348)) (.spT (.lf 13343807 13343807) (.lf 9920045 25514283))) (.spC (.spT (.lf 13276706 13276706) (.lf 9881521 25417971)) (.spT (.lf 7228450 18559416) (.lf 9842996 25326476)))))))) (.spC (.lf 21863061 56401211) (.spC (.lf 21009035 54180744) (.spC (.lf 20680769 53278012) (.spC (.lf 20519200 52914483) (.lf 20519200 52914483)))))) (.spC (.lf 37633758 97408990) (.spC (.lf 36751716 95203887) (.spC (.lf 36464594 94306629) (.spC (.lf 36322154 93950529) (.lf 36322154 93950529)))))) (.spC (.lf 69028106 179895189) (.spC (.lf 68219182 177738061) (.spC (.lf 67886081 176871997) (.lf 67886081 176871997))))) (.spC (.lf 131544426 346906870) (.spC (.lf 130645196 344851488) (.lf 130645196 344851488)))) (.spC (.lf 254289479 687695270) (.lf 254289479 687695270))) (.spC (.lf 490246642 1383146748) (.lf 490246642 1383146748))) (.lf 920894975 2726213837)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B11_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B11_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B11_sub_1_p2 c4_B11_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B11_sub_1_p4 c4_B11_sub_1_p5)))) c4_B11_sub_1_p6) c4_B11_sub_1_p7) c4_B11_sub_1_p8) c4_B11_sub_1_p9) c4_B11_sub_1_p10) c4_B11_sub_1_p11) c4_B11_sub_1_p12)

theorem c4_B11_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_3_p0 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 14209197 36557085) (.lf 14209197 36557085)) (.spC (.lf 13989325 35842502) (.lf 13934680 35651242))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p1 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 13745353 35138490) (.spT (.lf 11124474 28211702) (.lf 13691660 34950566))) (.spC (.spT (.lf 10942525 27845260) (.lf 13598478 34644499)) (.spT (.lf 10857369 27567470) (.lf 13492653 34313796)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p2 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10783479 27312247) (.lf 13400828 34012661)) (.spT (.lf 10595682 26960687) (.lf 13296542 33712837))) (.spC (.spT (.lf 10533918 26715936) (.lf 13219034 33428727)) (.spT (.lf 10451942 26382808) (.lf 13116162 33145829)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p3 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10370947 26155169) (.lf 13014522 32865782)) (.spT (.lf 10310416 25941136) (.lf 12938562 32612581))) (.spC (.spT (.lf 10249885 25714885) (.lf 12862601 32347164)) (.spT (.lf 10180090 25310192) (.lf 12775016 32096919)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p4 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10020486 25097124) (.lf 12699230 31843590)) (.spT (.lf 9962001 24914140) (.lf 12625110 31621230))) (.spC (.spT (.lf 9903287 24718523) (.lf 12550701 31386083)) (.spT (.lf 9748006 24330510) (.lf 12477448 31154115)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p5 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9682336 24147414) (.lf 12393390 30925049)) (.spT (.lf 9635151 23975095) (.lf 12332993 30719700))) (.spC (.spT (.lf 9579032 23810786) (.lf 12261161 30516109)) (.spT (.lf 9532351 23640306) (.lf 12201409 30312951)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p6 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9486412 23471704) (.lf 12142607 30112192)) (.spT (.lf 9430990 23321325) (.lf 12071667 29923018))) (.spC (.spT (.lf 9385002 22977401) (.lf 12012803 29734602)) (.spT (.lf 9152525 22823147) (.lf 11954318 29547450)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_3_p7 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9107987 22669346) (.lf 11896146 29360928)) (.spT (.lf 9063601 22528036) (.lf 11838173 29187008))) (.spC (.spT (.lf 9023925 22389992) (.lf 11786351 29019815)) (.spT (.lf 8984327 22069078) (.lf 11734632 28853162)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_3 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 14209197 36557085) (.lf 14209197 36557085)) (.spC (.lf 13989325 35842502) (.lf 13934680 35651242))) (.spC (.spC (.lf 13745353 35138490) (.spT (.lf 11124474 28211702) (.lf 13691660 34950566))) (.spC (.spT (.lf 10942525 27845260) (.lf 13598478 34644499)) (.spT (.lf 10857369 27567470) (.lf 13492653 34313796))))) (.spC (.spC (.spC (.spT (.lf 10783479 27312247) (.lf 13400828 34012661)) (.spT (.lf 10595682 26960687) (.lf 13296542 33712837))) (.spC (.spT (.lf 10533918 26715936) (.lf 13219034 33428727)) (.spT (.lf 10451942 26382808) (.lf 13116162 33145829)))) (.spC (.spC (.spT (.lf 10370947 26155169) (.lf 13014522 32865782)) (.spT (.lf 10310416 25941136) (.lf 12938562 32612581))) (.spC (.spT (.lf 10249885 25714885) (.lf 12862601 32347164)) (.spT (.lf 10180090 25310192) (.lf 12775016 32096919)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10020486 25097124) (.lf 12699230 31843590)) (.spT (.lf 9962001 24914140) (.lf 12625110 31621230))) (.spC (.spT (.lf 9903287 24718523) (.lf 12550701 31386083)) (.spT (.lf 9748006 24330510) (.lf 12477448 31154115)))) (.spC (.spC (.spT (.lf 9682336 24147414) (.lf 12393390 30925049)) (.spT (.lf 9635151 23975095) (.lf 12332993 30719700))) (.spC (.spT (.lf 9579032 23810786) (.lf 12261161 30516109)) (.spT (.lf 9532351 23640306) (.lf 12201409 30312951))))) (.spC (.spC (.spC (.spT (.lf 9486412 23471704) (.lf 12142607 30112192)) (.spT (.lf 9430990 23321325) (.lf 12071667 29923018))) (.spC (.spT (.lf 9385002 22977401) (.lf 12012803 29734602)) (.spT (.lf 9152525 22823147) (.lf 11954318 29547450)))) (.spC (.spC (.spT (.lf 9107987 22669346) (.lf 11896146 29360928)) (.spT (.lf 9063601 22528036) (.lf 11838173 29187008))) (.spC (.spT (.lf 9023925 22389992) (.lf 11786351 29019815)) (.spT (.lf 8984327 22069078) (.lf 11734632 28853162))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B11_sub_3_p0 c4_B11_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B11_sub_3_p2 c4_B11_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B11_sub_3_p4 c4_B11_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B11_sub_3_p6 c4_B11_sub_3_p7)))

private theorem c4_B11_sub_4_p0 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8942669 21932084) (.lf 11680221 28684712)) (.spT (.lf 8907805 21799031) (.lf 11634684 28525333))) (.spC (.spT (.lf 8864309 21672960) (.lf 11577874 28366419)) (.spT (.lf 8829784 21541202) (.lf 11532780 28208590)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p1 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8795558 21421397) (.lf 11488076 28062941)) (.spT (.lf 8752737 21308313) (.lf 11432146 27917522))) (.spC (.spT (.lf 8718613 21189227) (.lf 11387576 27772669)) (.spT (.lf 8596003 20893369) (.lf 11343180 27628382)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p2 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8474387 20776387) (.lf 11299182 27485276)) (.spT (.lf 8441348 20670388) (.lf 11255131 27353122))) (.spC (.spT (.lf 8416682 20558340) (.lf 11222242 27221546)) (.spT (.lf 8383868 20453063) (.lf 11178491 27090292)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p3 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8359312 20341967) (.lf 11145750 26959756)) (.spT (.lf 8326723 20074797) (.lf 11102297 26840259))) (.spC (.spT (.lf 8294259 19982100) (.lf 11059013 26721186)) (.spT (.lf 8261923 19879028) (.lf 11015898 26591840)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p4 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8238823 19784381) (.lf 10985097 26478424)) (.spT (.lf 8206702 19681998) (.lf 10942270 26349944))) (.spC (.spT (.lf 8182667 19594751) (.lf 10910223 26243168)) (.spT (.lf 8158741 19507854) (.lf 10878322 26136831)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p5 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8134969 19410977) (.lf 10846625 26020640)) (.spT (.lf 7934436 19162211) (.lf 10804338 25914922))) (.spC (.spT (.lf 7911281 19076775) (.lf 10772808 25809780)) (.spT (.lf 7888126 19001891) (.lf 10741278 25715190)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p6 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7865432 18917411) (.lf 10710375 25611395)) (.spT (.lf 7842411 18842961) (.lf 10679028 25517353))) (.spC (.spT (.lf 7819525 18748026) (.lf 10647863 25402941)) (.spT (.lf 7796638 18674011) (.lf 10616699 25309447)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_4_p7 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 7781119 18603168) (.lf 10595567 25225397)) (.spT (.lf 7758367 18354189) (.lf 10564585 25122126))) (.spC (.spT (.lf 7735689 18281390) (.lf 10533705 25029545)) (.spT (.lf 7713048 18218926) (.lf 10502874 24947330)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_4 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 8942669 21932084) (.lf 11680221 28684712)) (.spT (.lf 8907805 21799031) (.lf 11634684 28525333))) (.spC (.spT (.lf 8864309 21672960) (.lf 11577874 28366419)) (.spT (.lf 8829784 21541202) (.lf 11532780 28208590)))) (.spC (.spC (.spT (.lf 8795558 21421397) (.lf 11488076 28062941)) (.spT (.lf 8752737 21308313) (.lf 11432146 27917522))) (.spC (.spT (.lf 8718613 21189227) (.lf 11387576 27772669)) (.spT (.lf 8596003 20893369) (.lf 11343180 27628382))))) (.spC (.spC (.spC (.spT (.lf 8474387 20776387) (.lf 11299182 27485276)) (.spT (.lf 8441348 20670388) (.lf 11255131 27353122))) (.spC (.spT (.lf 8416682 20558340) (.lf 11222242 27221546)) (.spT (.lf 8383868 20453063) (.lf 11178491 27090292)))) (.spC (.spC (.spT (.lf 8359312 20341967) (.lf 11145750 26959756)) (.spT (.lf 8326723 20074797) (.lf 11102297 26840259))) (.spC (.spT (.lf 8294259 19982100) (.lf 11059013 26721186)) (.spT (.lf 8261923 19879028) (.lf 11015898 26591840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8238823 19784381) (.lf 10985097 26478424)) (.spT (.lf 8206702 19681998) (.lf 10942270 26349944))) (.spC (.spT (.lf 8182667 19594751) (.lf 10910223 26243168)) (.spT (.lf 8158741 19507854) (.lf 10878322 26136831)))) (.spC (.spC (.spT (.lf 8134969 19410977) (.lf 10846625 26020640)) (.spT (.lf 7934436 19162211) (.lf 10804338 25914922))) (.spC (.spT (.lf 7911281 19076775) (.lf 10772808 25809780)) (.spT (.lf 7888126 19001891) (.lf 10741278 25715190))))) (.spC (.spC (.spC (.spT (.lf 7865432 18917411) (.lf 10710375 25611395)) (.spT (.lf 7842411 18842961) (.lf 10679028 25517353))) (.spC (.spT (.lf 7819525 18748026) (.lf 10647863 25402941)) (.spT (.lf 7796638 18674011) (.lf 10616699 25309447)))) (.spC (.spC (.spT (.lf 7781119 18603168) (.lf 10595567 25225397)) (.spT (.lf 7758367 18354189) (.lf 10564585 25122126))) (.spC (.spT (.lf 7735689 18281390) (.lf 10533705 25029545)) (.spT (.lf 7713048 18218926) (.lf 10502874 24947330))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B11_sub_4_p0 c4_B11_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B11_sub_4_p2 c4_B11_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B11_sub_4_p4 c4_B11_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B11_sub_4_p6 c4_B11_sub_4_p7)))

private theorem c4_B11_sub_5_p0 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 24390512 62556455) (.lf 24390512 62556455)) (.spC (.lf 23686940 59976689) (.lf 23686940 59976689))) (.spC (.spC (.lf 23098578 57983680) (.lf 23098578 57983680)) (.spC (.lf 22740461 56327386) (.lf 22740461 56327386)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_5_p1 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 22442072 54955459) (.lf 22442072 54955459)) (.spC (.lf 22180611 53822461) (.lf 22180611 53822461))) (.spC (.spC (.lf 21966092 52899103) (.lf 21966092 52899103)) (.spC (.lf 21837885 52087127) (.lf 21837885 52087127)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_5 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 24390512 62556455) (.lf 24390512 62556455)) (.spC (.lf 23686940 59976689) (.lf 23686940 59976689))) (.spC (.spC (.lf 23098578 57983680) (.lf 23098578 57983680)) (.spC (.lf 22740461 56327386) (.lf 22740461 56327386)))) (.spC (.spC (.spC (.lf 22442072 54955459) (.lf 22442072 54955459)) (.spC (.lf 22180611 53822461) (.lf 22180611 53822461))) (.spC (.spC (.lf 21966092 52899103) (.lf 21966092 52899103)) (.spC (.lf 21837885 52087127) (.lf 21837885 52087127))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B11_sub_5_p0 c4_B11_sub_5_p1)

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B11_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 11326761 29169455) (.spC (.spC (.lf 10854755 27981230) (.spC (.lf 10663949 27451213) (.spC (.lf 10559809 27180449) (.spC (.spT (.lf 14496055 14496055) (.lf 10539104 27138958)) (.spT (.lf 14409594 14409594) (.lf 10498015 27005421)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14324669 14324669) (.lf 10456946 26894289)) (.spT (.lf 14241241 14241241) (.lf 10405986 26771986))) (.spC (.spT (.lf 14159270 14159270) (.lf 10355225 26660251)) (.spT (.lf 14078718 14078718) (.lf 10314853 26549230)))) (.spC (.spC (.spT (.lf 13999550 13999550) (.lf 10275261 26439842)) (.spT (.lf 13921729 13921729) (.lf 10235202 26319664))) (.spC (.spT (.lf 13845221 13845221) (.lf 10185361 26219944)) (.spT (.lf 13769994 13769994) (.lf 10155551 26110637))))) (.spC (.spC (.spC (.spT (.lf 13696015 13696015) (.lf 10115628 26012603)) (.spT (.lf 13623255 13623255) (.lf 10066427 25904362))) (.spC (.spT (.lf 13551682 13551682) (.lf 10027124 25806057)) (.spT (.lf 13481268 13481268) (.lf 9987994 25708231)))) (.spC (.spC (.spT (.lf 13411985 13411985) (.lf 9949165 25611348)) (.spT (.lf 13343807 13343807) (.lf 9920045 25514283))) (.spC (.spT (.lf 13276706 13276706) (.lf 9881521 25417971)) (.spT (.lf 7228450 18559416) (.lf 9842996 25326476)))))))) (.spC (.lf 21863061 56401211) (.spC (.lf 21009035 54180744) (.spC (.lf 20680769 53278012) (.spC (.lf 20519200 52914483) (.lf 20519200 52914483)))))) (.spC (.lf 37633758 97408990) (.spC (.lf 36751716 95203887) (.spC (.lf 36464594 94306629) (.spC (.lf 36322154 93950529) (.lf 36322154 93950529)))))) (.spC (.lf 69028106 179895189) (.spC (.lf 68219182 177738061) (.spC (.lf 67886081 176871997) (.lf 67886081 176871997))))) (.spC (.lf 131544426 346906870) (.spC (.lf 130645196 344851488) (.lf 130645196 344851488)))) (.spC (.lf 254289479 687695270) (.lf 254289479 687695270))) (.spC (.lf 490246642 1383146748) (.lf 490246642 1383146748))) (.lf 920894975 2726213837)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 14209197 36557085) (.lf 14209197 36557085)) (.spC (.lf 13989325 35842502) (.lf 13934680 35651242))) (.spC (.spC (.lf 13745353 35138490) (.spT (.lf 11124474 28211702) (.lf 13691660 34950566))) (.spC (.spT (.lf 10942525 27845260) (.lf 13598478 34644499)) (.spT (.lf 10857369 27567470) (.lf 13492653 34313796))))) (.spC (.spC (.spC (.spT (.lf 10783479 27312247) (.lf 13400828 34012661)) (.spT (.lf 10595682 26960687) (.lf 13296542 33712837))) (.spC (.spT (.lf 10533918 26715936) (.lf 13219034 33428727)) (.spT (.lf 10451942 26382808) (.lf 13116162 33145829)))) (.spC (.spC (.spT (.lf 10370947 26155169) (.lf 13014522 32865782)) (.spT (.lf 10310416 25941136) (.lf 12938562 32612581))) (.spC (.spT (.lf 10249885 25714885) (.lf 12862601 32347164)) (.spT (.lf 10180090 25310192) (.lf 12775016 32096919)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10020486 25097124) (.lf 12699230 31843590)) (.spT (.lf 9962001 24914140) (.lf 12625110 31621230))) (.spC (.spT (.lf 9903287 24718523) (.lf 12550701 31386083)) (.spT (.lf 9748006 24330510) (.lf 12477448 31154115)))) (.spC (.spC (.spT (.lf 9682336 24147414) (.lf 12393390 30925049)) (.spT (.lf 9635151 23975095) (.lf 12332993 30719700))) (.spC (.spT (.lf 9579032 23810786) (.lf 12261161 30516109)) (.spT (.lf 9532351 23640306) (.lf 12201409 30312951))))) (.spC (.spC (.spC (.spT (.lf 9486412 23471704) (.lf 12142607 30112192)) (.spT (.lf 9430990 23321325) (.lf 12071667 29923018))) (.spC (.spT (.lf 9385002 22977401) (.lf 12012803 29734602)) (.spT (.lf 9152525 22823147) (.lf 11954318 29547450)))) (.spC (.spC (.spT (.lf 9107987 22669346) (.lf 11896146 29360928)) (.spT (.lf 9063601 22528036) (.lf 11838173 29187008))) (.spC (.spT (.lf 9023925 22389992) (.lf 11786351 29019815)) (.spT (.lf 8984327 22069078) (.lf 11734632 28853162))))))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 8942669 21932084) (.lf 11680221 28684712)) (.spT (.lf 8907805 21799031) (.lf 11634684 28525333))) (.spC (.spT (.lf 8864309 21672960) (.lf 11577874 28366419)) (.spT (.lf 8829784 21541202) (.lf 11532780 28208590)))) (.spC (.spC (.spT (.lf 8795558 21421397) (.lf 11488076 28062941)) (.spT (.lf 8752737 21308313) (.lf 11432146 27917522))) (.spC (.spT (.lf 8718613 21189227) (.lf 11387576 27772669)) (.spT (.lf 8596003 20893369) (.lf 11343180 27628382))))) (.spC (.spC (.spC (.spT (.lf 8474387 20776387) (.lf 11299182 27485276)) (.spT (.lf 8441348 20670388) (.lf 11255131 27353122))) (.spC (.spT (.lf 8416682 20558340) (.lf 11222242 27221546)) (.spT (.lf 8383868 20453063) (.lf 11178491 27090292)))) (.spC (.spC (.spT (.lf 8359312 20341967) (.lf 11145750 26959756)) (.spT (.lf 8326723 20074797) (.lf 11102297 26840259))) (.spC (.spT (.lf 8294259 19982100) (.lf 11059013 26721186)) (.spT (.lf 8261923 19879028) (.lf 11015898 26591840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8238823 19784381) (.lf 10985097 26478424)) (.spT (.lf 8206702 19681998) (.lf 10942270 26349944))) (.spC (.spT (.lf 8182667 19594751) (.lf 10910223 26243168)) (.spT (.lf 8158741 19507854) (.lf 10878322 26136831)))) (.spC (.spC (.spT (.lf 8134969 19410977) (.lf 10846625 26020640)) (.spT (.lf 7934436 19162211) (.lf 10804338 25914922))) (.spC (.spT (.lf 7911281 19076775) (.lf 10772808 25809780)) (.spT (.lf 7888126 19001891) (.lf 10741278 25715190))))) (.spC (.spC (.spC (.spT (.lf 7865432 18917411) (.lf 10710375 25611395)) (.spT (.lf 7842411 18842961) (.lf 10679028 25517353))) (.spC (.spT (.lf 7819525 18748026) (.lf 10647863 25402941)) (.spT (.lf 7796638 18674011) (.lf 10616699 25309447)))) (.spC (.spC (.spT (.lf 7781119 18603168) (.lf 10595567 25225397)) (.spT (.lf 7758367 18354189) (.lf 10564585 25122126))) (.spC (.spT (.lf 7735689 18281390) (.lf 10533705 25029545)) (.spT (.lf 7713048 18218926) (.lf 10502874 24947330))))))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 24390512 62556455) (.lf 24390512 62556455)) (.spC (.lf 23686940 59976689) (.lf 23686940 59976689))) (.spC (.spC (.lf 23098578 57983680) (.lf 23098578 57983680)) (.spC (.lf 22740461 56327386) (.lf 22740461 56327386)))) (.spC (.spC (.spC (.lf 22442072 54955459) (.lf 22442072 54955459)) (.spC (.lf 22180611 53822461) (.lf 22180611 53822461))) (.spC (.spC (.lf 21966092 52899103) (.lf 21966092 52899103)) (.spC (.lf 21837885 52087127) (.lf 21837885 52087127))))) = true) :=
  ⟨c4_B11_bot_s0_0, c4_B11_sub_1, c4_B11_bot_s0_1, c4_B11_sub_3, c4_B11_sub_4, c4_B11_sub_5⟩
