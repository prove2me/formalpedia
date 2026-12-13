-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:59.33461+00:00
-- url     : https://prove2.me/submissions/8e3f388e-ff78-49e4-9142-37fb6a202613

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

theorem c4_B6_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B6_sub_1_p0 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 14590515 25662258) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p1 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 13982503 24621446) (.spC (.lf 13709407 24129874) (.spC (.lf 13602302 23922358) (.spC (.spT (.lf 14156996 14156996) (.lf 13575632 23869017)) (.spT (.lf 14072556 14072556) (.lf 13509473 23763164)))))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p2 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13989618 13989618) (.lf 13456940 23652943)) (.spT (.lf 13908141 13908141) (.lf 13391360 23548016))) (.spC (.spT (.lf 13828088 13828088) (.lf 13339241 23456765)) (.spT (.lf 13749420 13749420) (.lf 13287236 23352756)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p3 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13672104 13672104) (.lf 13222176 23248891)) (.spT (.lf 13596103 13596103) (.lf 13170577 23158593))) (.spC (.spT (.lf 13521385 13521385) (.lf 13119429 23068971)) (.spT (.lf 13447917 13447917) (.lf 13068281 22979463)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p4 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13375669 13375669) (.lf 13017871 22878487)) (.spT (.lf 13304610 13304610) (.lf 12967168 22789757))) (.spC (.spT (.lf 13234711 13234711) (.lf 12916638 22701410)) (.spT (.lf 13165944 13165944) (.lf 12866281 22613285)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p5 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13098282 13098282) (.lf 12816289 22525890)) (.spT (.lf 13031698 13031698) (.lf 12766323 22450941))) (.spC (.spT (.lf 12966167 12966167) (.lf 12716527 22363719)) (.spT (.lf 9311367 16345856) (.lf 12679308 22289281)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p6 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 28143668 49629283) (.spC (.lf 27044306 47705400) (.spC (.lf 26621739 46913086) (.spC (.lf 26413757 46549117) (.lf 26413757 46549117))))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p7 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 48422341 85736220) (.spC (.lf 47287442 83750148) (.spC (.lf 46871830 83011282) (.spC (.lf 46688737 82690869) (.lf 46688737 82690869))))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p8 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 88753096 158530974) (.spC (.lf 87713021 156450823) (.spC (.lf 87199077 155765565) (.lf 87199077 155765565)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p9 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 168584779 306212106) (.spC (.lf 167596978 304236503) (.lf 167596978 304236503))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p10 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 324702248 609298217) (.lf 324702248 609298217)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p11 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 620756706 1237930400) (.lf 620756706 1237930400)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_1_p12 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1146010358 2508400294) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_1 :
    evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 14590515 25662258) (.spC (.spC (.lf 13982503 24621446) (.spC (.lf 13709407 24129874) (.spC (.lf 13602302 23922358) (.spC (.spT (.lf 14156996 14156996) (.lf 13575632 23869017)) (.spT (.lf 14072556 14072556) (.lf 13509473 23763164)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13989618 13989618) (.lf 13456940 23652943)) (.spT (.lf 13908141 13908141) (.lf 13391360 23548016))) (.spC (.spT (.lf 13828088 13828088) (.lf 13339241 23456765)) (.spT (.lf 13749420 13749420) (.lf 13287236 23352756)))) (.spC (.spC (.spT (.lf 13672104 13672104) (.lf 13222176 23248891)) (.spT (.lf 13596103 13596103) (.lf 13170577 23158593))) (.spC (.spT (.lf 13521385 13521385) (.lf 13119429 23068971)) (.spT (.lf 13447917 13447917) (.lf 13068281 22979463))))) (.spC (.spC (.spC (.spT (.lf 13375669 13375669) (.lf 13017871 22878487)) (.spT (.lf 13304610 13304610) (.lf 12967168 22789757))) (.spC (.spT (.lf 13234711 13234711) (.lf 12916638 22701410)) (.spT (.lf 13165944 13165944) (.lf 12866281 22613285)))) (.spC (.spC (.spT (.lf 13098282 13098282) (.lf 12816289 22525890)) (.spT (.lf 13031698 13031698) (.lf 12766323 22450941))) (.spC (.spT (.lf 12966167 12966167) (.lf 12716527 22363719)) (.spT (.lf 9311367 16345856) (.lf 12679308 22289281)))))))) (.spC (.lf 28143668 49629283) (.spC (.lf 27044306 47705400) (.spC (.lf 26621739 46913086) (.spC (.lf 26413757 46549117) (.lf 26413757 46549117)))))) (.spC (.lf 48422341 85736220) (.spC (.lf 47287442 83750148) (.spC (.lf 46871830 83011282) (.spC (.lf 46688737 82690869) (.lf 46688737 82690869)))))) (.spC (.lf 88753096 158530974) (.spC (.lf 87713021 156450823) (.spC (.lf 87199077 155765565) (.lf 87199077 155765565))))) (.spC (.lf 168584779 306212106) (.spC (.lf 167596978 304236503) (.lf 167596978 304236503)))) (.spC (.lf 324702248 609298217) (.lf 324702248 609298217))) (.spC (.lf 620756706 1237930400) (.lf 620756706 1237930400))) (.lf 1146010358 2508400294)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B6_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B6_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B6_sub_1_p2 c4_B6_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B6_sub_1_p4 c4_B6_sub_1_p5)))) c4_B6_sub_1_p6) c4_B6_sub_1_p7) c4_B6_sub_1_p8) c4_B6_sub_1_p9) c4_B6_sub_1_p10) c4_B6_sub_1_p11) c4_B6_sub_1_p12)

theorem c4_B6_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B6_sub_3_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15031024 26398582) (.lf 18411206 32367840)) (.spT (.lf 14849481 26063427) (.lf 18232457 32010341))) (.spC (.spT (.lf 14669650 25713840) (.lf 18054954 31708649)) (.spT (.lf 14555490 25391940) (.lf 17914449 31410075)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14428208 25139894) (.lf 17757794 31105403)) (.spT (.lf 14247100 24901296) (.lf 17619601 30820380))) (.spC (.spT (.lf 14054314 24593853) (.lf 17465556 30529413)) (.spT (.lf 13951778 24314582) (.lf 17338132 30274565)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p2 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13838714 24096752) (.lf 17197625 30008435)) (.spT (.lf 13611040 23886068) (.lf 17080521 29757497))) (.spC (.spT (.lf 13505296 23418010) (.lf 16947822 29508634)) (.spT (.lf 13413244 23359995) (.lf 16832306 29277602)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p3 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13308841 23144029) (.lf 16701291 29015576)) (.spT (.lf 13231163 22837378) (.lf 16603812 28804373))) (.spC (.spT (.lf 13140991 22668166) (.lf 16490655 28594495)) (.spT (.lf 13051422 22483760) (.lf 16378256 28369696)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p4 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12830735 22193801) (.lf 16260733 28164539)) (.spT (.lf 12755701 22038534) (.lf 16165641 27974355))) (.spC (.spT (.lf 12681007 21852519) (.lf 16070980 27753582)) (.spT (.lf 12544583 21636951) (.lf 15977180 27565983)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p5 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12409021 21422385) (.lf 15883547 27378715)) (.spT (.lf 12336595 21271739) (.lf 15790841 27193304))) (.spC (.spT (.lf 12264637 21030203) (.lf 15698736 27039875)) (.spT (.lf 12131950 20881736) (.lf 15606930 26856264)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p6 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12061240 20734402) (.lf 15515967 26674108)) (.spT (.lf 11953844 20606331) (.lf 15455475 26522881))) (.spC (.spT (.lf 11883938 20355598) (.lf 15365091 26357587)) (.spT (.lf 11814576 20226217) (.lf 15275412 26193175)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_3_p7 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11757554 20107505) (.lf 15201686 26045663)) (.spT (.lf 11700312 19988395) (.lf 15127676 25897643))) (.spC (.spT (.lf 11631844 19875242) (.lf 15039152 25749911)) (.spT (.lf 11469460 19634530) (.lf 14980520 25603330)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_3 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15031024 26398582) (.lf 18411206 32367840)) (.spT (.lf 14849481 26063427) (.lf 18232457 32010341))) (.spC (.spT (.lf 14669650 25713840) (.lf 18054954 31708649)) (.spT (.lf 14555490 25391940) (.lf 17914449 31410075)))) (.spC (.spC (.spT (.lf 14428208 25139894) (.lf 17757794 31105403)) (.spT (.lf 14247100 24901296) (.lf 17619601 30820380))) (.spC (.spT (.lf 14054314 24593853) (.lf 17465556 30529413)) (.spT (.lf 13951778 24314582) (.lf 17338132 30274565))))) (.spC (.spC (.spC (.spT (.lf 13838714 24096752) (.lf 17197625 30008435)) (.spT (.lf 13611040 23886068) (.lf 17080521 29757497))) (.spC (.spT (.lf 13505296 23418010) (.lf 16947822 29508634)) (.spT (.lf 13413244 23359995) (.lf 16832306 29277602)))) (.spC (.spC (.spT (.lf 13308841 23144029) (.lf 16701291 29015576)) (.spT (.lf 13231163 22837378) (.lf 16603812 28804373))) (.spC (.spT (.lf 13140991 22668166) (.lf 16490655 28594495)) (.spT (.lf 13051422 22483760) (.lf 16378256 28369696)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12830735 22193801) (.lf 16260733 28164539)) (.spT (.lf 12755701 22038534) (.lf 16165641 27974355))) (.spC (.spT (.lf 12681007 21852519) (.lf 16070980 27753582)) (.spT (.lf 12544583 21636951) (.lf 15977180 27565983)))) (.spC (.spC (.spT (.lf 12409021 21422385) (.lf 15883547 27378715)) (.spT (.lf 12336595 21271739) (.lf 15790841 27193304))) (.spC (.spT (.lf 12264637 21030203) (.lf 15698736 27039875)) (.spT (.lf 12131950 20881736) (.lf 15606930 26856264))))) (.spC (.spC (.spC (.spT (.lf 12061240 20734402) (.lf 15515967 26674108)) (.spT (.lf 11953844 20606331) (.lf 15455475 26522881))) (.spC (.spT (.lf 11883938 20355598) (.lf 15365091 26357587)) (.spT (.lf 11814576 20226217) (.lf 15275412 26193175)))) (.spC (.spC (.spT (.lf 11757554 20107505) (.lf 15201686 26045663)) (.spT (.lf 11700312 19988395) (.lf 15127676 25897643))) (.spC (.spT (.lf 11631844 19875242) (.lf 15039152 25749911)) (.spT (.lf 11469460 19634530) (.lf 14980520 25603330))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B6_sub_3_p0 c4_B6_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B6_sub_3_p2 c4_B6_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B6_sub_3_p4 c4_B6_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B6_sub_3_p6 c4_B6_sub_3_p7)))

private theorem c4_B6_sub_4_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11411277 19525137) (.lf 14904524 25463659)) (.spT (.lf 11366831 19417653) (.lf 14846474 25333045))) (.spC (.spT (.lf 11311448 19309113) (.lf 14774136 25195683)) (.spT (.lf 11267349 19080292) (.lf 14716537 25058885)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11212243 18979870) (.lf 14644562 24929223)) (.spT (.lf 11054608 18888965) (.lf 14587524 24815147))) (.spC (.spT (.lf 11000746 18676593) (.lf 14516448 24687310)) (.spT (.lf 10957858 18572690) (.lf 14459853 24559973)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p2 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 10910362 18479678) (.lf 10910362 18479678)) (.lf 14397179 24441010)) (.spT (.spC (.lf 10867826 18390660) (.lf 10825374 18348208)) (.lf 14341049 24328751))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p3 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 10793741 18291417) (.spT (.lf 12303087 12303087) (.lf 10762026 18238559))) (.lf 14285138 24216929)) (.spT (.spC (.lf 10672084 18102497) (.spT (.lf 12217326 12217326) (.lf 10703350 18123341))) (.lf 14229446 24105544))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p4 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12175062 12175062) (.lf 10682351 18073670)) (.spT (.lf 12133201 12133201) (.lf 10651207 18011382))) (.lf 14173926 24001389)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p5 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8882004 14974300) (.lf 10625201 17962638)) (.spT (.lf 8856058 14926127) (.lf 10594163 17905735))) (.lf 14125551 23890817)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p6 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8838761 14881235) (.lf 10573471 17855024)) (.spT (.lf 8812917 14838403) (.lf 10542555 17803496))) (.lf 14070480 23794443)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_4_p7 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8787146 14793745) (.lf 10511726 17750168)) (.spT (.lf 8765682 14754750) (.lf 10486050 17703952))) (.lf 14022482 23684732)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_4 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 11411277 19525137) (.lf 14904524 25463659)) (.spT (.lf 11366831 19417653) (.lf 14846474 25333045))) (.spC (.spT (.lf 11311448 19309113) (.lf 14774136 25195683)) (.spT (.lf 11267349 19080292) (.lf 14716537 25058885)))) (.spC (.spC (.spT (.lf 11212243 18979870) (.lf 14644562 24929223)) (.spT (.lf 11054608 18888965) (.lf 14587524 24815147))) (.spC (.spT (.lf 11000746 18676593) (.lf 14516448 24687310)) (.spT (.lf 10957858 18572690) (.lf 14459853 24559973))))) (.spC (.spC (.spC (.spT (.spC (.lf 10910362 18479678) (.lf 10910362 18479678)) (.lf 14397179 24441010)) (.spT (.spC (.lf 10867826 18390660) (.lf 10825374 18348208)) (.lf 14341049 24328751))) (.spC (.spT (.spC (.lf 10793741 18291417) (.spT (.lf 12303087 12303087) (.lf 10762026 18238559))) (.lf 14285138 24216929)) (.spT (.spC (.lf 10672084 18102497) (.spT (.lf 12217326 12217326) (.lf 10703350 18123341))) (.lf 14229446 24105544)))) (.spC (.spC (.spT (.spC (.spT (.lf 12175062 12175062) (.lf 10682351 18073670)) (.spT (.lf 12133201 12133201) (.lf 10651207 18011382))) (.lf 14173926 24001389)) (.spT (.spC (.spT (.lf 8882004 14974300) (.lf 10625201 17962638)) (.spT (.lf 8856058 14926127) (.lf 10594163 17905735))) (.lf 14125551 23890817))) (.spC (.spT (.spC (.spT (.lf 8838761 14881235) (.lf 10573471 17855024)) (.spT (.lf 8812917 14838403) (.lf 10542555 17803496))) (.lf 14070480 23794443)) (.spT (.spC (.spT (.lf 8787146 14793745) (.lf 10511726 17750168)) (.spT (.lf 8765682 14754750) (.lf 10486050 17703952))) (.lf 14022482 23684732)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B6_sub_4_p0 c4_B6_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) c4_B6_sub_4_p2 c4_B6_sub_4_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B6_sub_4_p4 c4_B6_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B6_sub_4_p6 c4_B6_sub_4_p7))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B6_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 14590515 25662258) (.spC (.spC (.lf 13982503 24621446) (.spC (.lf 13709407 24129874) (.spC (.lf 13602302 23922358) (.spC (.spT (.lf 14156996 14156996) (.lf 13575632 23869017)) (.spT (.lf 14072556 14072556) (.lf 13509473 23763164)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13989618 13989618) (.lf 13456940 23652943)) (.spT (.lf 13908141 13908141) (.lf 13391360 23548016))) (.spC (.spT (.lf 13828088 13828088) (.lf 13339241 23456765)) (.spT (.lf 13749420 13749420) (.lf 13287236 23352756)))) (.spC (.spC (.spT (.lf 13672104 13672104) (.lf 13222176 23248891)) (.spT (.lf 13596103 13596103) (.lf 13170577 23158593))) (.spC (.spT (.lf 13521385 13521385) (.lf 13119429 23068971)) (.spT (.lf 13447917 13447917) (.lf 13068281 22979463))))) (.spC (.spC (.spC (.spT (.lf 13375669 13375669) (.lf 13017871 22878487)) (.spT (.lf 13304610 13304610) (.lf 12967168 22789757))) (.spC (.spT (.lf 13234711 13234711) (.lf 12916638 22701410)) (.spT (.lf 13165944 13165944) (.lf 12866281 22613285)))) (.spC (.spC (.spT (.lf 13098282 13098282) (.lf 12816289 22525890)) (.spT (.lf 13031698 13031698) (.lf 12766323 22450941))) (.spC (.spT (.lf 12966167 12966167) (.lf 12716527 22363719)) (.spT (.lf 9311367 16345856) (.lf 12679308 22289281)))))))) (.spC (.lf 28143668 49629283) (.spC (.lf 27044306 47705400) (.spC (.lf 26621739 46913086) (.spC (.lf 26413757 46549117) (.lf 26413757 46549117)))))) (.spC (.lf 48422341 85736220) (.spC (.lf 47287442 83750148) (.spC (.lf 46871830 83011282) (.spC (.lf 46688737 82690869) (.lf 46688737 82690869)))))) (.spC (.lf 88753096 158530974) (.spC (.lf 87713021 156450823) (.spC (.lf 87199077 155765565) (.lf 87199077 155765565))))) (.spC (.lf 168584779 306212106) (.spC (.lf 167596978 304236503) (.lf 167596978 304236503)))) (.spC (.lf 324702248 609298217) (.lf 324702248 609298217))) (.spC (.lf 620756706 1237930400) (.lf 620756706 1237930400))) (.lf 1146010358 2508400294)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15031024 26398582) (.lf 18411206 32367840)) (.spT (.lf 14849481 26063427) (.lf 18232457 32010341))) (.spC (.spT (.lf 14669650 25713840) (.lf 18054954 31708649)) (.spT (.lf 14555490 25391940) (.lf 17914449 31410075)))) (.spC (.spC (.spT (.lf 14428208 25139894) (.lf 17757794 31105403)) (.spT (.lf 14247100 24901296) (.lf 17619601 30820380))) (.spC (.spT (.lf 14054314 24593853) (.lf 17465556 30529413)) (.spT (.lf 13951778 24314582) (.lf 17338132 30274565))))) (.spC (.spC (.spC (.spT (.lf 13838714 24096752) (.lf 17197625 30008435)) (.spT (.lf 13611040 23886068) (.lf 17080521 29757497))) (.spC (.spT (.lf 13505296 23418010) (.lf 16947822 29508634)) (.spT (.lf 13413244 23359995) (.lf 16832306 29277602)))) (.spC (.spC (.spT (.lf 13308841 23144029) (.lf 16701291 29015576)) (.spT (.lf 13231163 22837378) (.lf 16603812 28804373))) (.spC (.spT (.lf 13140991 22668166) (.lf 16490655 28594495)) (.spT (.lf 13051422 22483760) (.lf 16378256 28369696)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12830735 22193801) (.lf 16260733 28164539)) (.spT (.lf 12755701 22038534) (.lf 16165641 27974355))) (.spC (.spT (.lf 12681007 21852519) (.lf 16070980 27753582)) (.spT (.lf 12544583 21636951) (.lf 15977180 27565983)))) (.spC (.spC (.spT (.lf 12409021 21422385) (.lf 15883547 27378715)) (.spT (.lf 12336595 21271739) (.lf 15790841 27193304))) (.spC (.spT (.lf 12264637 21030203) (.lf 15698736 27039875)) (.spT (.lf 12131950 20881736) (.lf 15606930 26856264))))) (.spC (.spC (.spC (.spT (.lf 12061240 20734402) (.lf 15515967 26674108)) (.spT (.lf 11953844 20606331) (.lf 15455475 26522881))) (.spC (.spT (.lf 11883938 20355598) (.lf 15365091 26357587)) (.spT (.lf 11814576 20226217) (.lf 15275412 26193175)))) (.spC (.spC (.spT (.lf 11757554 20107505) (.lf 15201686 26045663)) (.spT (.lf 11700312 19988395) (.lf 15127676 25897643))) (.spC (.spT (.lf 11631844 19875242) (.lf 15039152 25749911)) (.spT (.lf 11469460 19634530) (.lf 14980520 25603330))))))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 11411277 19525137) (.lf 14904524 25463659)) (.spT (.lf 11366831 19417653) (.lf 14846474 25333045))) (.spC (.spT (.lf 11311448 19309113) (.lf 14774136 25195683)) (.spT (.lf 11267349 19080292) (.lf 14716537 25058885)))) (.spC (.spC (.spT (.lf 11212243 18979870) (.lf 14644562 24929223)) (.spT (.lf 11054608 18888965) (.lf 14587524 24815147))) (.spC (.spT (.lf 11000746 18676593) (.lf 14516448 24687310)) (.spT (.lf 10957858 18572690) (.lf 14459853 24559973))))) (.spC (.spC (.spC (.spT (.spC (.lf 10910362 18479678) (.lf 10910362 18479678)) (.lf 14397179 24441010)) (.spT (.spC (.lf 10867826 18390660) (.lf 10825374 18348208)) (.lf 14341049 24328751))) (.spC (.spT (.spC (.lf 10793741 18291417) (.spT (.lf 12303087 12303087) (.lf 10762026 18238559))) (.lf 14285138 24216929)) (.spT (.spC (.lf 10672084 18102497) (.spT (.lf 12217326 12217326) (.lf 10703350 18123341))) (.lf 14229446 24105544)))) (.spC (.spC (.spT (.spC (.spT (.lf 12175062 12175062) (.lf 10682351 18073670)) (.spT (.lf 12133201 12133201) (.lf 10651207 18011382))) (.lf 14173926 24001389)) (.spT (.spC (.spT (.lf 8882004 14974300) (.lf 10625201 17962638)) (.spT (.lf 8856058 14926127) (.lf 10594163 17905735))) (.lf 14125551 23890817))) (.spC (.spT (.spC (.spT (.lf 8838761 14881235) (.lf 10573471 17855024)) (.spT (.lf 8812917 14838403) (.lf 10542555 17803496))) (.lf 14070480 23794443)) (.spT (.spC (.spT (.lf 8787146 14793745) (.lf 10511726 17750168)) (.spT (.lf 8765682 14754750) (.lf 10486050 17703952))) (.lf 14022482 23684732)))))) = true) :=
  ⟨c4_B6_bot_s0_0, c4_B6_sub_1, c4_B6_bot_s0_1, c4_B6_sub_3, c4_B6_sub_4⟩
