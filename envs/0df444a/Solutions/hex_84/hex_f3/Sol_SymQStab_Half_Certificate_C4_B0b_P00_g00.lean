-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:27:27.36243+00:00
-- url     : https://prove2.me/submissions/744fd531-7b31-4e7c-8818-0ae37099f63c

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

theorem c4_B0b_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_1_p0 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 17256743 17622821) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p1 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 16549440 16897382) (.spC (.lf 16242371 16574151) (.spC (.lf 16083754 16415534) (.spC (.spT (.lf 12159434 12159434) (.lf 16044349 16383948)) (.spT (.lf 12086909 12086909) (.lf 15981798 16313578)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p2 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12015674 12015674) (.lf 15905196 16238190)) (.spT (.lf 11945693 11945693) (.lf 15843187 16168430))) (.spC (.spT (.lf 11876935 11876935) (.lf 15766061 16098961)) (.spT (.lf 11809368 11809368) (.lf 15712252 16029778)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p3 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11742961 11742961) (.lf 15643206 15960822)) (.spT (.lf 11677683 11677683) (.lf 15574629 15899865))) (.spC (.spT (.lf 11613508 11613508) (.lf 15513909 15831555)) (.spT (.lf 11550407 11550407) (.lf 15453426 15771071)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p4 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11488353 11488353) (.lf 15387499 15704714)) (.spT (.lf 11427320 11427320) (.lf 15327509 15644724))) (.spC (.spT (.lf 11367284 11367284) (.lf 15267752 15584967)) (.spT (.lf 11308220 11308220) (.lf 15215669 15525444)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p5 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11250105 11250105) (.lf 15156360 15466051)) (.spT (.lf 11192917 11192917) (.lf 15097270 15406962))) (.spC (.spT (.lf 11136632 11136632) (.lf 15038397 15348089)) (.spT (.lf 11081230 11081230) (.lf 14987071 15296763)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p6 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 33227024 34097960) (.spC (.lf 31929093 32735133) (.spC (.lf 31399021 32205060) (.spC (.lf 31169047 31975087) (.spC (.lf 31062512 31853332) (.lf 31062512 31853332)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p7 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 57048115 58945000) (.spC (.lf 55822471 57607935) (.spC (.lf 55277330 57062793) (.spC (.lf 55034412 56846866) (.lf 55034412 56846866))))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p8 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 104191379 109242135) (.spC (.lf 102970386 107817644) (.spC (.lf 102467601 107314859) (.lf 102467601 107314859)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p9 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 196482241 212017583) (.spC (.lf 195330978 210674443) (.lf 195330978 210674443))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p10 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 373665151 426990282) (.lf 373665151 426990282)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p11 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 701273004 898229547) (.lf 701273004 898229547)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_1_p12 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1272640034 2038212554) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_1 :
    evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17256743 17622821) (.spC (.spC (.lf 16549440 16897382) (.spC (.lf 16242371 16574151) (.spC (.lf 16083754 16415534) (.spC (.spT (.lf 12159434 12159434) (.lf 16044349 16383948)) (.spT (.lf 12086909 12086909) (.lf 15981798 16313578)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12015674 12015674) (.lf 15905196 16238190)) (.spT (.lf 11945693 11945693) (.lf 15843187 16168430))) (.spC (.spT (.lf 11876935 11876935) (.lf 15766061 16098961)) (.spT (.lf 11809368 11809368) (.lf 15712252 16029778)))) (.spC (.spC (.spT (.lf 11742961 11742961) (.lf 15643206 15960822)) (.spT (.lf 11677683 11677683) (.lf 15574629 15899865))) (.spC (.spT (.lf 11613508 11613508) (.lf 15513909 15831555)) (.spT (.lf 11550407 11550407) (.lf 15453426 15771071))))) (.spC (.spC (.spC (.spT (.lf 11488353 11488353) (.lf 15387499 15704714)) (.spT (.lf 11427320 11427320) (.lf 15327509 15644724))) (.spC (.spT (.lf 11367284 11367284) (.lf 15267752 15584967)) (.spT (.lf 11308220 11308220) (.lf 15215669 15525444)))) (.spC (.spC (.spT (.lf 11250105 11250105) (.lf 15156360 15466051)) (.spT (.lf 11192917 11192917) (.lf 15097270 15406962))) (.spC (.spT (.lf 11136632 11136632) (.lf 15038397 15348089)) (.spT (.lf 11081230 11081230) (.lf 14987071 15296763)))))))) (.spC (.lf 33227024 34097960) (.spC (.lf 31929093 32735133) (.spC (.lf 31399021 32205060) (.spC (.lf 31169047 31975087) (.spC (.lf 31062512 31853332) (.lf 31062512 31853332))))))) (.spC (.lf 57048115 58945000) (.spC (.lf 55822471 57607935) (.spC (.lf 55277330 57062793) (.spC (.lf 55034412 56846866) (.lf 55034412 56846866)))))) (.spC (.lf 104191379 109242135) (.spC (.lf 102970386 107817644) (.spC (.lf 102467601 107314859) (.lf 102467601 107314859))))) (.spC (.lf 196482241 212017583) (.spC (.lf 195330978 210674443) (.lf 195330978 210674443)))) (.spC (.lf 373665151 426990282) (.lf 373665151 426990282))) (.spC (.lf 701273004 898229547) (.lf 701273004 898229547))) (.lf 1272640034 2038212554)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B0b_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B0b_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B0b_sub_1_p2 c4_B0b_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B0b_sub_1_p4 c4_B0b_sub_1_p5)))) c4_B0b_sub_1_p6) c4_B0b_sub_1_p7) c4_B0b_sub_1_p8) c4_B0b_sub_1_p9) c4_B0b_sub_1_p10) c4_B0b_sub_1_p11) c4_B0b_sub_1_p12)

theorem c4_B0b_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_3_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17804494 18167466) (.lf 17804494 18167466)) (.lf 17752485 18115457)) (.spC (.lf 25736856 26290943) (.lf 25736856 26290943))) (.spT (.lf 17715666 17715666) (.lf 21512445 22002704))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17511534 17511534) (.lf 21324383 21793735)) (.spT (.spC (.lf 17124838 17470395) (.lf 17124838 17470395)) (.lf 21127511 21596862))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16933942 17311493) (.lf 16933942 17311493)) (.lf 20942460 21401817)) (.spT (.spC (.lf 16777375 17145492) (.lf 16777375 17145492)) (.lf 20748831 21197998))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16566623 16935369) (.lf 16713099 16713099)) (.lf 20587648 21036815)) (.spT (.spC (.spT (.lf 14600273 14600273) (.lf 16461865 16797204)) (.spT (.lf 14514090 14514090) (.lf 16365597 16708959))) (.lf 20417585 20856748))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14429174 14429174) (.lf 16296971 16624677)) (.spT (.lf 14345496 14345496) (.lf 16201945 16529650))) (.lf 20252451 20690943)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩ ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14263029 14263029) (.lf 16130872 16459493)) (.spT (.lf 14181748 14181748) (.lf 16052338 16380959))) (.lf 20085075 20523567)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14101627 14101627) (.lf 15966345 16293839)) (.spT (.lf 14022641 14022641) (.lf 15880630 16215916))) (.lf 19928729 20357370)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13944765 13944765) (.lf 15810974 16137244)) (.spT (.lf 13867977 13867977) (.lf 15733998 16060268))) (.lf 19783264 20202207)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13792254 13792254) (.lf 15665305 15977028)) (.spT (.lf 13717574 13717574) (.lf 15581289 15893011))) (.lf 19629668 20048621)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13643915 13643915) (.lf 15520000 15832654)) (.spT (.lf 13571256 13571256) (.lf 15452095 15757204))) (.lf 19486386 19905339)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p10 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13499578 13499578) (.lf 15376796 15680692)) (.spT (.lf 13428859 13428859) (.lf 15301861 15605757))) (.lf 19353628 19763098)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_3_p11 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13359082 13359082) (.lf 15256106 15551454)) (.spT (.lf 13290226 13290226) (.lf 15167235 15469989))) (.lf 19221843 19621899)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17804494 18167466) (.lf 17804494 18167466)) (.lf 17752485 18115457)) (.spC (.lf 25736856 26290943) (.lf 25736856 26290943))) (.spT (.lf 17715666 17715666) (.lf 21512445 22002704))) (.spC (.spT (.lf 17511534 17511534) (.lf 21324383 21793735)) (.spT (.spC (.lf 17124838 17470395) (.lf 17124838 17470395)) (.lf 21127511 21596862)))) (.spC (.spC (.spT (.spC (.lf 16933942 17311493) (.lf 16933942 17311493)) (.lf 20942460 21401817)) (.spT (.spC (.lf 16777375 17145492) (.lf 16777375 17145492)) (.lf 20748831 21197998))) (.spC (.spT (.spC (.lf 16566623 16935369) (.lf 16713099 16713099)) (.lf 20587648 21036815)) (.spT (.spC (.spT (.lf 14600273 14600273) (.lf 16461865 16797204)) (.spT (.lf 14514090 14514090) (.lf 16365597 16708959))) (.lf 20417585 20856748))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14429174 14429174) (.lf 16296971 16624677)) (.spT (.lf 14345496 14345496) (.lf 16201945 16529650))) (.lf 20252451 20690943)) (.spT (.spC (.spT (.lf 14263029 14263029) (.lf 16130872 16459493)) (.spT (.lf 14181748 14181748) (.lf 16052338 16380959))) (.lf 20085075 20523567))) (.spC (.spT (.spC (.spT (.lf 14101627 14101627) (.lf 15966345 16293839)) (.spT (.lf 14022641 14022641) (.lf 15880630 16215916))) (.lf 19928729 20357370)) (.spT (.spC (.spT (.lf 13944765 13944765) (.lf 15810974 16137244)) (.spT (.lf 13867977 13867977) (.lf 15733998 16060268))) (.lf 19783264 20202207)))) (.spC (.spC (.spT (.spC (.spT (.lf 13792254 13792254) (.lf 15665305 15977028)) (.spT (.lf 13717574 13717574) (.lf 15581289 15893011))) (.lf 19629668 20048621)) (.spT (.spC (.spT (.lf 13643915 13643915) (.lf 15520000 15832654)) (.spT (.lf 13571256 13571256) (.lf 15452095 15757204))) (.lf 19486386 19905339))) (.spC (.spT (.spC (.spT (.lf 13499578 13499578) (.lf 15376796 15680692)) (.spT (.lf 13428859 13428859) (.lf 15301861 15605757))) (.lf 19353628 19763098)) (.spT (.spC (.spT (.lf 13359082 13359082) (.lf 15256106 15551454)) (.spT (.lf 13290226 13290226) (.lf 15167235 15469989))) (.lf 19221843 19621899)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B0b_sub_3_p0 c4_B0b_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩) (by decide +kernel) c4_B0b_sub_3_p2 c4_B0b_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩) (by decide +kernel) c4_B0b_sub_3_p4 c4_B0b_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩) (by decide +kernel) c4_B0b_sub_3_p6 c4_B0b_sub_3_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩) (by decide +kernel) c4_B0b_sub_3_p8 c4_B0b_sub_3_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩) (by decide +kernel) c4_B0b_sub_3_p10 c4_B0b_sub_3_p11))))

private theorem c4_B0b_sub_4_p0 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13222275 13222275) (.lf 15105810 15403496)) (.spT (.lf 13155209 13155209) (.lf 15039621 15337307))) (.lf 19088074 19489741)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p1 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13089013 13089013) (.lf 14973682 15270093)) (.spT (.lf 13023669 13023669) (.lf 14900640 15204355))) (.lf 18958034 19350412)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p2 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12959160 12959160) (.lf 14841557 15138799)) (.spT (.lf 12895471 12895471) (.lf 14783807 15073831))) (.lf 18829128 19221578)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p3 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12832586 12832586) (.lf 14718976 15009648)) (.spT (.lf 12770490 12770490) (.lf 14661592 14952265))) (.lf 18710014 19102464)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12709168 12709168) (.lf 14604264 14887815)) (.spT (.lf 12648605 12648605) (.lf 14540147 14823699))) (.lf 18582308 18974741)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p5 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12588788 12588788) (.lf 14488991 14766977)) (.spT (.lf 12529703 12529703) (.lf 14432614 14710600))) (.lf 22740106 22740106)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p6 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12471336 12471336) (.lf 14369311 14650996)) (.spT (.lf 12413675 12413675) (.lf 14320269 14594948))) (.lf 22627890 22627890)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p7 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12356706 12356706) (.lf 14262447 14537848)) (.spT (.lf 12300417 12300417) (.lf 14200075 14475475))) (.lf 22518548 22518548)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p8 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12244796 12244796) (.lf 14146127 14421788)) (.spT (.lf 12189832 12189832) (.lf 14091030 14366691))) (.lf 22411975 22411975)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p9 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12135511 12135511) (.lf 14043005 14310363)) (.spT (.lf 12081824 12081824) (.lf 13988203 14255561))) (.lf 22308073 22308073)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p10 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12028760 12028760) (.lf 13931062 14196908)) (.spT (.lf 11976306 11976306) (.lf 13883631 14149477))) (.lf 22206748 22206748)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p11 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11924453 11924453) (.lf 13829570 14109427)) (.spT (.lf 11873191 11873191) (.lf 13789132 14048771))) (.lf 22107910 22107910)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p12 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11822510 11822510) (.lf 13735506 14000153)) (.spT (.lf 11772399 11772399) (.lf 13688582 13946525))) (.lf 22011473 22011473)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p13 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11722849 11722849) (.lf 13635267 13893785)) (.spT (.lf 11673851 11673851) (.lf 13595281 13853799))) (.lf 21917355 21917355)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p14 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11625395 11625395) (.lf 13542483 13801511)) (.spT (.lf 11577473 11577473) (.lf 13489428 13748455))) (.lf 21825479 21825479)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_4_p15 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11530075 11530075) (.lf 13447822 13705740)) (.spT (.lf 11483194 11483194) (.lf 13408424 13653210))) (.lf 21735770 21735770)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_4 :
    evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13222275 13222275) (.lf 15105810 15403496)) (.spT (.lf 13155209 13155209) (.lf 15039621 15337307))) (.lf 19088074 19489741)) (.spT (.spC (.spT (.lf 13089013 13089013) (.lf 14973682 15270093)) (.spT (.lf 13023669 13023669) (.lf 14900640 15204355))) (.lf 18958034 19350412))) (.spC (.spT (.spC (.spT (.lf 12959160 12959160) (.lf 14841557 15138799)) (.spT (.lf 12895471 12895471) (.lf 14783807 15073831))) (.lf 18829128 19221578)) (.spT (.spC (.spT (.lf 12832586 12832586) (.lf 14718976 15009648)) (.spT (.lf 12770490 12770490) (.lf 14661592 14952265))) (.lf 18710014 19102464)))) (.spC (.spC (.spT (.spC (.spT (.lf 12709168 12709168) (.lf 14604264 14887815)) (.spT (.lf 12648605 12648605) (.lf 14540147 14823699))) (.lf 18582308 18974741)) (.spT (.spC (.spT (.lf 12588788 12588788) (.lf 14488991 14766977)) (.spT (.lf 12529703 12529703) (.lf 14432614 14710600))) (.lf 22740106 22740106))) (.spC (.spT (.spC (.spT (.lf 12471336 12471336) (.lf 14369311 14650996)) (.spT (.lf 12413675 12413675) (.lf 14320269 14594948))) (.lf 22627890 22627890)) (.spT (.spC (.spT (.lf 12356706 12356706) (.lf 14262447 14537848)) (.spT (.lf 12300417 12300417) (.lf 14200075 14475475))) (.lf 22518548 22518548))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12244796 12244796) (.lf 14146127 14421788)) (.spT (.lf 12189832 12189832) (.lf 14091030 14366691))) (.lf 22411975 22411975)) (.spT (.spC (.spT (.lf 12135511 12135511) (.lf 14043005 14310363)) (.spT (.lf 12081824 12081824) (.lf 13988203 14255561))) (.lf 22308073 22308073))) (.spC (.spT (.spC (.spT (.lf 12028760 12028760) (.lf 13931062 14196908)) (.spT (.lf 11976306 11976306) (.lf 13883631 14149477))) (.lf 22206748 22206748)) (.spT (.spC (.spT (.lf 11924453 11924453) (.lf 13829570 14109427)) (.spT (.lf 11873191 11873191) (.lf 13789132 14048771))) (.lf 22107910 22107910)))) (.spC (.spC (.spT (.spC (.spT (.lf 11822510 11822510) (.lf 13735506 14000153)) (.spT (.lf 11772399 11772399) (.lf 13688582 13946525))) (.lf 22011473 22011473)) (.spT (.spC (.spT (.lf 11722849 11722849) (.lf 13635267 13893785)) (.spT (.lf 11673851 11673851) (.lf 13595281 13853799))) (.lf 21917355 21917355))) (.spC (.spT (.spC (.spT (.lf 11625395 11625395) (.lf 13542483 13801511)) (.spT (.lf 11577473 11577473) (.lf 13489428 13748455))) (.lf 21825479 21825479)) (.spT (.spC (.spT (.lf 11530075 11530075) (.lf 13447822 13705740)) (.spT (.lf 11483194 11483194) (.lf 13408424 13653210))) (.lf 21735770 21735770)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p0 c4_B0b_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p2 c4_B0b_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p4 c4_B0b_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p6 c4_B0b_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p8 c4_B0b_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p10 c4_B0b_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p12 c4_B0b_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B0b_sub_4_p14 c4_B0b_sub_4_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17256743 17622821) (.spC (.spC (.lf 16549440 16897382) (.spC (.lf 16242371 16574151) (.spC (.lf 16083754 16415534) (.spC (.spT (.lf 12159434 12159434) (.lf 16044349 16383948)) (.spT (.lf 12086909 12086909) (.lf 15981798 16313578)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12015674 12015674) (.lf 15905196 16238190)) (.spT (.lf 11945693 11945693) (.lf 15843187 16168430))) (.spC (.spT (.lf 11876935 11876935) (.lf 15766061 16098961)) (.spT (.lf 11809368 11809368) (.lf 15712252 16029778)))) (.spC (.spC (.spT (.lf 11742961 11742961) (.lf 15643206 15960822)) (.spT (.lf 11677683 11677683) (.lf 15574629 15899865))) (.spC (.spT (.lf 11613508 11613508) (.lf 15513909 15831555)) (.spT (.lf 11550407 11550407) (.lf 15453426 15771071))))) (.spC (.spC (.spC (.spT (.lf 11488353 11488353) (.lf 15387499 15704714)) (.spT (.lf 11427320 11427320) (.lf 15327509 15644724))) (.spC (.spT (.lf 11367284 11367284) (.lf 15267752 15584967)) (.spT (.lf 11308220 11308220) (.lf 15215669 15525444)))) (.spC (.spC (.spT (.lf 11250105 11250105) (.lf 15156360 15466051)) (.spT (.lf 11192917 11192917) (.lf 15097270 15406962))) (.spC (.spT (.lf 11136632 11136632) (.lf 15038397 15348089)) (.spT (.lf 11081230 11081230) (.lf 14987071 15296763)))))))) (.spC (.lf 33227024 34097960) (.spC (.lf 31929093 32735133) (.spC (.lf 31399021 32205060) (.spC (.lf 31169047 31975087) (.spC (.lf 31062512 31853332) (.lf 31062512 31853332))))))) (.spC (.lf 57048115 58945000) (.spC (.lf 55822471 57607935) (.spC (.lf 55277330 57062793) (.spC (.lf 55034412 56846866) (.lf 55034412 56846866)))))) (.spC (.lf 104191379 109242135) (.spC (.lf 102970386 107817644) (.spC (.lf 102467601 107314859) (.lf 102467601 107314859))))) (.spC (.lf 196482241 212017583) (.spC (.lf 195330978 210674443) (.lf 195330978 210674443)))) (.spC (.lf 373665151 426990282) (.lf 373665151 426990282))) (.spC (.lf 701273004 898229547) (.lf 701273004 898229547))) (.lf 1272640034 2038212554)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17804494 18167466) (.lf 17804494 18167466)) (.lf 17752485 18115457)) (.spC (.lf 25736856 26290943) (.lf 25736856 26290943))) (.spT (.lf 17715666 17715666) (.lf 21512445 22002704))) (.spC (.spT (.lf 17511534 17511534) (.lf 21324383 21793735)) (.spT (.spC (.lf 17124838 17470395) (.lf 17124838 17470395)) (.lf 21127511 21596862)))) (.spC (.spC (.spT (.spC (.lf 16933942 17311493) (.lf 16933942 17311493)) (.lf 20942460 21401817)) (.spT (.spC (.lf 16777375 17145492) (.lf 16777375 17145492)) (.lf 20748831 21197998))) (.spC (.spT (.spC (.lf 16566623 16935369) (.lf 16713099 16713099)) (.lf 20587648 21036815)) (.spT (.spC (.spT (.lf 14600273 14600273) (.lf 16461865 16797204)) (.spT (.lf 14514090 14514090) (.lf 16365597 16708959))) (.lf 20417585 20856748))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14429174 14429174) (.lf 16296971 16624677)) (.spT (.lf 14345496 14345496) (.lf 16201945 16529650))) (.lf 20252451 20690943)) (.spT (.spC (.spT (.lf 14263029 14263029) (.lf 16130872 16459493)) (.spT (.lf 14181748 14181748) (.lf 16052338 16380959))) (.lf 20085075 20523567))) (.spC (.spT (.spC (.spT (.lf 14101627 14101627) (.lf 15966345 16293839)) (.spT (.lf 14022641 14022641) (.lf 15880630 16215916))) (.lf 19928729 20357370)) (.spT (.spC (.spT (.lf 13944765 13944765) (.lf 15810974 16137244)) (.spT (.lf 13867977 13867977) (.lf 15733998 16060268))) (.lf 19783264 20202207)))) (.spC (.spC (.spT (.spC (.spT (.lf 13792254 13792254) (.lf 15665305 15977028)) (.spT (.lf 13717574 13717574) (.lf 15581289 15893011))) (.lf 19629668 20048621)) (.spT (.spC (.spT (.lf 13643915 13643915) (.lf 15520000 15832654)) (.spT (.lf 13571256 13571256) (.lf 15452095 15757204))) (.lf 19486386 19905339))) (.spC (.spT (.spC (.spT (.lf 13499578 13499578) (.lf 15376796 15680692)) (.spT (.lf 13428859 13428859) (.lf 15301861 15605757))) (.lf 19353628 19763098)) (.spT (.spC (.spT (.lf 13359082 13359082) (.lf 15256106 15551454)) (.spT (.lf 13290226 13290226) (.lf 15167235 15469989))) (.lf 19221843 19621899)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13222275 13222275) (.lf 15105810 15403496)) (.spT (.lf 13155209 13155209) (.lf 15039621 15337307))) (.lf 19088074 19489741)) (.spT (.spC (.spT (.lf 13089013 13089013) (.lf 14973682 15270093)) (.spT (.lf 13023669 13023669) (.lf 14900640 15204355))) (.lf 18958034 19350412))) (.spC (.spT (.spC (.spT (.lf 12959160 12959160) (.lf 14841557 15138799)) (.spT (.lf 12895471 12895471) (.lf 14783807 15073831))) (.lf 18829128 19221578)) (.spT (.spC (.spT (.lf 12832586 12832586) (.lf 14718976 15009648)) (.spT (.lf 12770490 12770490) (.lf 14661592 14952265))) (.lf 18710014 19102464)))) (.spC (.spC (.spT (.spC (.spT (.lf 12709168 12709168) (.lf 14604264 14887815)) (.spT (.lf 12648605 12648605) (.lf 14540147 14823699))) (.lf 18582308 18974741)) (.spT (.spC (.spT (.lf 12588788 12588788) (.lf 14488991 14766977)) (.spT (.lf 12529703 12529703) (.lf 14432614 14710600))) (.lf 22740106 22740106))) (.spC (.spT (.spC (.spT (.lf 12471336 12471336) (.lf 14369311 14650996)) (.spT (.lf 12413675 12413675) (.lf 14320269 14594948))) (.lf 22627890 22627890)) (.spT (.spC (.spT (.lf 12356706 12356706) (.lf 14262447 14537848)) (.spT (.lf 12300417 12300417) (.lf 14200075 14475475))) (.lf 22518548 22518548))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12244796 12244796) (.lf 14146127 14421788)) (.spT (.lf 12189832 12189832) (.lf 14091030 14366691))) (.lf 22411975 22411975)) (.spT (.spC (.spT (.lf 12135511 12135511) (.lf 14043005 14310363)) (.spT (.lf 12081824 12081824) (.lf 13988203 14255561))) (.lf 22308073 22308073))) (.spC (.spT (.spC (.spT (.lf 12028760 12028760) (.lf 13931062 14196908)) (.spT (.lf 11976306 11976306) (.lf 13883631 14149477))) (.lf 22206748 22206748)) (.spT (.spC (.spT (.lf 11924453 11924453) (.lf 13829570 14109427)) (.spT (.lf 11873191 11873191) (.lf 13789132 14048771))) (.lf 22107910 22107910)))) (.spC (.spC (.spT (.spC (.spT (.lf 11822510 11822510) (.lf 13735506 14000153)) (.spT (.lf 11772399 11772399) (.lf 13688582 13946525))) (.lf 22011473 22011473)) (.spT (.spC (.spT (.lf 11722849 11722849) (.lf 13635267 13893785)) (.spT (.lf 11673851 11673851) (.lf 13595281 13853799))) (.lf 21917355 21917355))) (.spC (.spT (.spC (.spT (.lf 11625395 11625395) (.lf 13542483 13801511)) (.spT (.lf 11577473 11577473) (.lf 13489428 13748455))) (.lf 21825479 21825479)) (.spT (.spC (.spT (.lf 11530075 11530075) (.lf 13447822 13705740)) (.spT (.lf 11483194 11483194) (.lf 13408424 13653210))) (.lf 21735770 21735770)))))) = true) :=
  ⟨c4_B0b_bot_s0_0, c4_B0b_sub_1, c4_B0b_bot_s0_1, c4_B0b_sub_3, c4_B0b_sub_4⟩
