-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:58.447644+00:00
-- url     : https://prove2.me/submissions/04844ca3-c4ac-44e7-a83b-8f4c5da523d5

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

theorem c4_B0d_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0d_sub_1_p0 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 17044069 18205577) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p1 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 16326270 17451889) (.spC (.lf 16039285 17133017) (.spC (.lf 15882651 16976383) (.spC (.spT (.lf 12288449 12288449) (.lf 15851509 16929670)) (.spT (.lf 12215155 12215155) (.lf 15789710 16852421)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p2 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12143164 12143164) (.lf 15709280 16773085)) (.spT (.lf 12072441 12072441) (.lf 15648035 16704185))) (.spC (.spT (.lf 12002953 12002953) (.lf 15579451 16635605)) (.spT (.lf 11934669 11934669) (.lf 15511120 16559681)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p3 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11867557 11867557) (.lf 15450517 16491538)) (.spT (.lf 11801587 11801587) (.lf 15382785 16416280))) (.spC (.spT (.lf 11736731 11736731) (.lf 15322813 16356366)) (.spT (.lf 11672960 11672960) (.lf 15263075 16289161)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p4 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11610248 11610248) (.lf 15196979 16222830)) (.spT (.lf 11548568 11548568) (.lf 15137731 16163583))) (.spC (.spT (.lf 11487894 11487894) (.lf 15078700 16097142)) (.spT (.lf 11428204 11428204) (.lf 15027237 16038327)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p5 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11369472 11369472) (.lf 14968647 15979737)) (.spT (.lf 11311677 11311677) (.lf 14910290 15914086))) (.spC (.spT (.lf 11254795 11254795) (.lf 14859440 15863239)) (.spT (.lf 11198805 11198805) (.lf 14801508 15798066)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p6 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 32815646 35223676) (.spC (.lf 31533784 33813629) (.spC (.lf 31010274 33290119) (.spC (.lf 30798290 33047851) (.lf 30677984 32897469))))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p7 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 56337255 60915193) (.spC (.lf 55016850 59594789) (.spC (.lf 54587031 58950060) (.spC (.lf 54373800 58736829) (.lf 54373800 58736829))))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p8 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 102928884 112874467) (.spC (.lf 101722687 111467236) (.spC (.lf 101225994 110970543) (.lf 101225994 110970543)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p9 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 194239363 219198618) (.spC (.lf 193101242 217870810) (.lf 193101242 217870810))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p10 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 369762560 441748250) (.lf 369762560 441748250)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p11 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 694329512 929530718) (.lf 694329512 929530718)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_1_p12 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1262182521 2106213943) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_1 :
    evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17044069 18205577) (.spC (.spC (.lf 16326270 17451889) (.spC (.lf 16039285 17133017) (.spC (.lf 15882651 16976383) (.spC (.spT (.lf 12288449 12288449) (.lf 15851509 16929670)) (.spT (.lf 12215155 12215155) (.lf 15789710 16852421)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12143164 12143164) (.lf 15709280 16773085)) (.spT (.lf 12072441 12072441) (.lf 15648035 16704185))) (.spC (.spT (.lf 12002953 12002953) (.lf 15579451 16635605)) (.spT (.lf 11934669 11934669) (.lf 15511120 16559681)))) (.spC (.spC (.spT (.lf 11867557 11867557) (.lf 15450517 16491538)) (.spT (.lf 11801587 11801587) (.lf 15382785 16416280))) (.spC (.spT (.lf 11736731 11736731) (.lf 15322813 16356366)) (.spT (.lf 11672960 11672960) (.lf 15263075 16289161))))) (.spC (.spC (.spC (.spT (.lf 11610248 11610248) (.lf 15196979 16222830)) (.spT (.lf 11548568 11548568) (.lf 15137731 16163583))) (.spC (.spT (.lf 11487894 11487894) (.lf 15078700 16097142)) (.spT (.lf 11428204 11428204) (.lf 15027237 16038327)))) (.spC (.spC (.spT (.lf 11369472 11369472) (.lf 14968647 15979737)) (.spT (.lf 11311677 11311677) (.lf 14910290 15914086))) (.spC (.spT (.lf 11254795 11254795) (.lf 14859440 15863239)) (.spT (.lf 11198805 11198805) (.lf 14801508 15798066)))))))) (.spC (.lf 32815646 35223676) (.spC (.lf 31533784 33813629) (.spC (.lf 31010274 33290119) (.spC (.lf 30798290 33047851) (.lf 30677984 32897469)))))) (.spC (.lf 56337255 60915193) (.spC (.lf 55016850 59594789) (.spC (.lf 54587031 58950060) (.spC (.lf 54373800 58736829) (.lf 54373800 58736829)))))) (.spC (.lf 102928884 112874467) (.spC (.lf 101722687 111467236) (.spC (.lf 101225994 110970543) (.lf 101225994 110970543))))) (.spC (.lf 194239363 219198618) (.spC (.lf 193101242 217870810) (.lf 193101242 217870810)))) (.spC (.lf 369762560 441748250) (.lf 369762560 441748250))) (.spC (.lf 694329512 929530718) (.lf 694329512 929530718))) (.lf 1262182521 2106213943)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B0d_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B0d_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B0d_sub_1_p2 c4_B0d_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B0d_sub_1_p4 c4_B0d_sub_1_p5)))) c4_B0d_sub_1_p6) c4_B0d_sub_1_p7) c4_B0d_sub_1_p8) c4_B0d_sub_1_p9) c4_B0d_sub_1_p10) c4_B0d_sub_1_p11) c4_B0d_sub_1_p12)

theorem c4_B0d_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0d_sub_3_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17569096 18777810) (.lf 17569096 18777810)) (.lf 17534848 18760686)) (.spC (.lf 25337436 27150565) (.lf 25337436 27150565))) (.spT (.lf 17903634 17903634) (.lf 21248714 22726248))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17697336 17697336) (.lf 21063338 22520241)) (.spT (.lf 17497625 17497625) (.lf 20858641 22315544))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 16734325 17908035) (.lf 20695591 22111827)) (.spT (.lf 16507826 17583410) (.lf 20514580 21910704))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16363016 17441567) (.lf 16363016 17441567)) (.lf 20334621 21730901)) (.spT (.spC (.lf 16235801 17297061) (.lf 16235801 17297061)) (.lf 20176529 21553047))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16096223 17149508) (.lf 16001910 17086632)) (.lf 20003074 21368906)) (.spT (.spC (.spT (.lf 14414364 14414364) (.lf 15931969 16989692)) (.spT (.lf 14332221 14332221) (.lf 15846188 16903910))) (.lf 19847408 21184053))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14251249 14251249) (.lf 15777444 16821787)) (.spT (.lf 14171425 14171425) (.lf 15692743 16737086))) (.lf 19692949 21029593)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14092723 14092723) (.lf 15623968 16658968)) (.spT (.lf 14015121 14015121) (.lf 15547902 16582901))) (.lf 19549274 20866763)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13938594 13938594) (.lf 15472557 16492644)) (.spT (.lf 13863122 13863122) (.lf 15397081 16417168))) (.lf 19397599 20705678)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p8 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13788681 13788681) (.lf 15336575 16354591)) (.spT (.lf 13715251 13715251) (.lf 15269440 16272538))) (.lf 19265450 20554651)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p9 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13642812 13642812) (.lf 15195086 16190905)) (.spT (.lf 13571343 13571343) (.lf 15121036 16116854))) (.lf 19124923 20404758)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_3_p10 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13500825 13500825) (.lf 15046498 16049509)) (.spT (.lf 13431239 13431239) (.lf 14995270 15976326))) (.lf 18994631 20265160)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17569096 18777810) (.lf 17569096 18777810)) (.lf 17534848 18760686)) (.spC (.lf 25337436 27150565) (.lf 25337436 27150565))) (.spT (.lf 17903634 17903634) (.lf 21248714 22726248))) (.spC (.spT (.lf 17697336 17697336) (.lf 21063338 22520241)) (.spT (.lf 17497625 17497625) (.lf 20858641 22315544)))) (.spC (.spC (.spT (.lf 16734325 17908035) (.lf 20695591 22111827)) (.spT (.lf 16507826 17583410) (.lf 20514580 21910704))) (.spC (.spT (.spC (.lf 16363016 17441567) (.lf 16363016 17441567)) (.lf 20334621 21730901)) (.spT (.spC (.lf 16235801 17297061) (.lf 16235801 17297061)) (.lf 20176529 21553047))))) (.spC (.spC (.spC (.spT (.spC (.lf 16096223 17149508) (.lf 16001910 17086632)) (.lf 20003074 21368906)) (.spT (.spC (.spT (.lf 14414364 14414364) (.lf 15931969 16989692)) (.spT (.lf 14332221 14332221) (.lf 15846188 16903910))) (.lf 19847408 21184053))) (.spC (.spT (.spC (.spT (.lf 14251249 14251249) (.lf 15777444 16821787)) (.spT (.lf 14171425 14171425) (.lf 15692743 16737086))) (.lf 19692949 21029593)) (.spT (.spC (.spT (.lf 14092723 14092723) (.lf 15623968 16658968)) (.spT (.lf 14015121 14015121) (.lf 15547902 16582901))) (.lf 19549274 20866763)))) (.spC (.spC (.spT (.spC (.spT (.lf 13938594 13938594) (.lf 15472557 16492644)) (.spT (.lf 13863122 13863122) (.lf 15397081 16417168))) (.lf 19397599 20705678)) (.spT (.spC (.spT (.lf 13788681 13788681) (.lf 15336575 16354591)) (.spT (.lf 13715251 13715251) (.lf 15269440 16272538))) (.lf 19265450 20554651))) (.spC (.spT (.spC (.spT (.lf 13642812 13642812) (.lf 15195086 16190905)) (.spT (.lf 13571343 13571343) (.lf 15121036 16116854))) (.lf 19124923 20404758)) (.spT (.spC (.spT (.lf 13500825 13500825) (.lf 15046498 16049509)) (.spT (.lf 13431239 13431239) (.lf 14995270 15976326))) (.lf 18994631 20265160)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B0d_sub_3_p0 c4_B0d_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩) (by decide +kernel) c4_B0d_sub_3_p2 c4_B0d_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩) (by decide +kernel) c4_B0d_sub_3_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩) (by decide +kernel) c4_B0d_sub_3_p5 c4_B0d_sub_3_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩) (by decide +kernel) c4_B0d_sub_3_p7 c4_B0d_sub_3_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩) (by decide +kernel) c4_B0d_sub_3_p9 c4_B0d_sub_3_p10))))

private theorem c4_B0d_sub_4_p0 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13362567 13362567) (.lf 14927634 15900050)) (.spT (.lf 13294790 13294790) (.lf 14862226 15834642))) (.lf 18862927 20115541)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p1 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13227891 13227891) (.lf 14797065 15762211)) (.spT (.lf 13161854 13161854) (.lf 14739320 15704466))) (.lf 18734421 19977856)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p2 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13096661 13096661) (.lf 14674885 15632691)) (.spT (.lf 13032296 13032296) (.lf 14603161 15546621))) (.lf 18616054 19850390)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p3 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12968744 12968744) (.lf 14552414 15502839)) (.spT (.lf 12905989 12905989) (.lf 14488588 15431921))) (.lf 18498288 19723566)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12844016 12844016) (.lf 14431658 15367927)) (.spT (.lf 12782811 12782811) (.lf 14375285 15304506))) (.lf 18380619 19597039)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p5 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12722359 12722359) (.lf 14318660 15240754)) (.spT (.lf 12662647 12662647) (.lf 14262782 15184877))) (.lf 18264343 19471818)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p6 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12603661 12603661) (.lf 14199547 15119498)) (.spT (.lf 12545388 12545388) (.lf 14144134 15064085))) (.lf 18157688 19347499)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p7 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12487814 12487814) (.lf 14095116 14998945)) (.spT (.lf 12430928 12430928) (.lf 14040164 14943993))) (.lf 18051709 19223857)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p8 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12374717 12374717) (.lf 13978350 14884108)) (.spT (.lf 12319169 12319169) (.lf 13937478 14829611))) (.lf 17947146 19119704)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p9 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12264273 12264273) (.lf 13880758 14770531)) (.spT (.lf 12210016 12210016) (.lf 13826852 14716625))) (.lf 17842294 18997377)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p10 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12156388 12156388) (.lf 13772866 14664291)) (.spT (.lf 12103378 12103378) (.lf 13725974 14604001))) (.lf 17738053 18893237)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p11 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12050975 12050975) (.lf 13679147 14554585)) (.spT (.lf 11999170 11999170) (.lf 13625817 14494588))) (.lf 22342481 22342481)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p12 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11947950 11947950) (.lf 13579752 14443576)) (.spT (.lf 11897308 11897308) (.lf 13533359 14390556))) (.lf 22245021 22245021)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p13 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11847232 11847232) (.lf 13484759 14339392)) (.spT (.lf 11797714 11797714) (.lf 13438825 14293458))) (.lf 22149905 22149905)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p14 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11748744 11748744) (.lf 13393057 14242753)) (.spT (.lf 11700313 11700313) (.lf 13347391 14197087))) (.lf 22057054 22057054)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_4_p15 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11652413 11652413) (.lf 13295329 14139856)) (.spT (.lf 11605034 11605034) (.lf 13256378 14094413))) (.lf 21966393 21966393)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_4 :
    evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13362567 13362567) (.lf 14927634 15900050)) (.spT (.lf 13294790 13294790) (.lf 14862226 15834642))) (.lf 18862927 20115541)) (.spT (.spC (.spT (.lf 13227891 13227891) (.lf 14797065 15762211)) (.spT (.lf 13161854 13161854) (.lf 14739320 15704466))) (.lf 18734421 19977856))) (.spC (.spT (.spC (.spT (.lf 13096661 13096661) (.lf 14674885 15632691)) (.spT (.lf 13032296 13032296) (.lf 14603161 15546621))) (.lf 18616054 19850390)) (.spT (.spC (.spT (.lf 12968744 12968744) (.lf 14552414 15502839)) (.spT (.lf 12905989 12905989) (.lf 14488588 15431921))) (.lf 18498288 19723566)))) (.spC (.spC (.spT (.spC (.spT (.lf 12844016 12844016) (.lf 14431658 15367927)) (.spT (.lf 12782811 12782811) (.lf 14375285 15304506))) (.lf 18380619 19597039)) (.spT (.spC (.spT (.lf 12722359 12722359) (.lf 14318660 15240754)) (.spT (.lf 12662647 12662647) (.lf 14262782 15184877))) (.lf 18264343 19471818))) (.spC (.spT (.spC (.spT (.lf 12603661 12603661) (.lf 14199547 15119498)) (.spT (.lf 12545388 12545388) (.lf 14144134 15064085))) (.lf 18157688 19347499)) (.spT (.spC (.spT (.lf 12487814 12487814) (.lf 14095116 14998945)) (.spT (.lf 12430928 12430928) (.lf 14040164 14943993))) (.lf 18051709 19223857))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12374717 12374717) (.lf 13978350 14884108)) (.spT (.lf 12319169 12319169) (.lf 13937478 14829611))) (.lf 17947146 19119704)) (.spT (.spC (.spT (.lf 12264273 12264273) (.lf 13880758 14770531)) (.spT (.lf 12210016 12210016) (.lf 13826852 14716625))) (.lf 17842294 18997377))) (.spC (.spT (.spC (.spT (.lf 12156388 12156388) (.lf 13772866 14664291)) (.spT (.lf 12103378 12103378) (.lf 13725974 14604001))) (.lf 17738053 18893237)) (.spT (.spC (.spT (.lf 12050975 12050975) (.lf 13679147 14554585)) (.spT (.lf 11999170 11999170) (.lf 13625817 14494588))) (.lf 22342481 22342481)))) (.spC (.spC (.spT (.spC (.spT (.lf 11947950 11947950) (.lf 13579752 14443576)) (.spT (.lf 11897308 11897308) (.lf 13533359 14390556))) (.lf 22245021 22245021)) (.spT (.spC (.spT (.lf 11847232 11847232) (.lf 13484759 14339392)) (.spT (.lf 11797714 11797714) (.lf 13438825 14293458))) (.lf 22149905 22149905))) (.spC (.spT (.spC (.spT (.lf 11748744 11748744) (.lf 13393057 14242753)) (.spT (.lf 11700313 11700313) (.lf 13347391 14197087))) (.lf 22057054 22057054)) (.spT (.spC (.spT (.lf 11652413 11652413) (.lf 13295329 14139856)) (.spT (.lf 11605034 11605034) (.lf 13256378 14094413))) (.lf 21966393 21966393)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p0 c4_B0d_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p2 c4_B0d_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p4 c4_B0d_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p6 c4_B0d_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p8 c4_B0d_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p10 c4_B0d_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p12 c4_B0d_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B0d_sub_4_p14 c4_B0d_sub_4_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17044069 18205577) (.spC (.spC (.lf 16326270 17451889) (.spC (.lf 16039285 17133017) (.spC (.lf 15882651 16976383) (.spC (.spT (.lf 12288449 12288449) (.lf 15851509 16929670)) (.spT (.lf 12215155 12215155) (.lf 15789710 16852421)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12143164 12143164) (.lf 15709280 16773085)) (.spT (.lf 12072441 12072441) (.lf 15648035 16704185))) (.spC (.spT (.lf 12002953 12002953) (.lf 15579451 16635605)) (.spT (.lf 11934669 11934669) (.lf 15511120 16559681)))) (.spC (.spC (.spT (.lf 11867557 11867557) (.lf 15450517 16491538)) (.spT (.lf 11801587 11801587) (.lf 15382785 16416280))) (.spC (.spT (.lf 11736731 11736731) (.lf 15322813 16356366)) (.spT (.lf 11672960 11672960) (.lf 15263075 16289161))))) (.spC (.spC (.spC (.spT (.lf 11610248 11610248) (.lf 15196979 16222830)) (.spT (.lf 11548568 11548568) (.lf 15137731 16163583))) (.spC (.spT (.lf 11487894 11487894) (.lf 15078700 16097142)) (.spT (.lf 11428204 11428204) (.lf 15027237 16038327)))) (.spC (.spC (.spT (.lf 11369472 11369472) (.lf 14968647 15979737)) (.spT (.lf 11311677 11311677) (.lf 14910290 15914086))) (.spC (.spT (.lf 11254795 11254795) (.lf 14859440 15863239)) (.spT (.lf 11198805 11198805) (.lf 14801508 15798066)))))))) (.spC (.lf 32815646 35223676) (.spC (.lf 31533784 33813629) (.spC (.lf 31010274 33290119) (.spC (.lf 30798290 33047851) (.lf 30677984 32897469)))))) (.spC (.lf 56337255 60915193) (.spC (.lf 55016850 59594789) (.spC (.lf 54587031 58950060) (.spC (.lf 54373800 58736829) (.lf 54373800 58736829)))))) (.spC (.lf 102928884 112874467) (.spC (.lf 101722687 111467236) (.spC (.lf 101225994 110970543) (.lf 101225994 110970543))))) (.spC (.lf 194239363 219198618) (.spC (.lf 193101242 217870810) (.lf 193101242 217870810)))) (.spC (.lf 369762560 441748250) (.lf 369762560 441748250))) (.spC (.lf 694329512 929530718) (.lf 694329512 929530718))) (.lf 1262182521 2106213943)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17569096 18777810) (.lf 17569096 18777810)) (.lf 17534848 18760686)) (.spC (.lf 25337436 27150565) (.lf 25337436 27150565))) (.spT (.lf 17903634 17903634) (.lf 21248714 22726248))) (.spC (.spT (.lf 17697336 17697336) (.lf 21063338 22520241)) (.spT (.lf 17497625 17497625) (.lf 20858641 22315544)))) (.spC (.spC (.spT (.lf 16734325 17908035) (.lf 20695591 22111827)) (.spT (.lf 16507826 17583410) (.lf 20514580 21910704))) (.spC (.spT (.spC (.lf 16363016 17441567) (.lf 16363016 17441567)) (.lf 20334621 21730901)) (.spT (.spC (.lf 16235801 17297061) (.lf 16235801 17297061)) (.lf 20176529 21553047))))) (.spC (.spC (.spC (.spT (.spC (.lf 16096223 17149508) (.lf 16001910 17086632)) (.lf 20003074 21368906)) (.spT (.spC (.spT (.lf 14414364 14414364) (.lf 15931969 16989692)) (.spT (.lf 14332221 14332221) (.lf 15846188 16903910))) (.lf 19847408 21184053))) (.spC (.spT (.spC (.spT (.lf 14251249 14251249) (.lf 15777444 16821787)) (.spT (.lf 14171425 14171425) (.lf 15692743 16737086))) (.lf 19692949 21029593)) (.spT (.spC (.spT (.lf 14092723 14092723) (.lf 15623968 16658968)) (.spT (.lf 14015121 14015121) (.lf 15547902 16582901))) (.lf 19549274 20866763)))) (.spC (.spC (.spT (.spC (.spT (.lf 13938594 13938594) (.lf 15472557 16492644)) (.spT (.lf 13863122 13863122) (.lf 15397081 16417168))) (.lf 19397599 20705678)) (.spT (.spC (.spT (.lf 13788681 13788681) (.lf 15336575 16354591)) (.spT (.lf 13715251 13715251) (.lf 15269440 16272538))) (.lf 19265450 20554651))) (.spC (.spT (.spC (.spT (.lf 13642812 13642812) (.lf 15195086 16190905)) (.spT (.lf 13571343 13571343) (.lf 15121036 16116854))) (.lf 19124923 20404758)) (.spT (.spC (.spT (.lf 13500825 13500825) (.lf 15046498 16049509)) (.spT (.lf 13431239 13431239) (.lf 14995270 15976326))) (.lf 18994631 20265160)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13362567 13362567) (.lf 14927634 15900050)) (.spT (.lf 13294790 13294790) (.lf 14862226 15834642))) (.lf 18862927 20115541)) (.spT (.spC (.spT (.lf 13227891 13227891) (.lf 14797065 15762211)) (.spT (.lf 13161854 13161854) (.lf 14739320 15704466))) (.lf 18734421 19977856))) (.spC (.spT (.spC (.spT (.lf 13096661 13096661) (.lf 14674885 15632691)) (.spT (.lf 13032296 13032296) (.lf 14603161 15546621))) (.lf 18616054 19850390)) (.spT (.spC (.spT (.lf 12968744 12968744) (.lf 14552414 15502839)) (.spT (.lf 12905989 12905989) (.lf 14488588 15431921))) (.lf 18498288 19723566)))) (.spC (.spC (.spT (.spC (.spT (.lf 12844016 12844016) (.lf 14431658 15367927)) (.spT (.lf 12782811 12782811) (.lf 14375285 15304506))) (.lf 18380619 19597039)) (.spT (.spC (.spT (.lf 12722359 12722359) (.lf 14318660 15240754)) (.spT (.lf 12662647 12662647) (.lf 14262782 15184877))) (.lf 18264343 19471818))) (.spC (.spT (.spC (.spT (.lf 12603661 12603661) (.lf 14199547 15119498)) (.spT (.lf 12545388 12545388) (.lf 14144134 15064085))) (.lf 18157688 19347499)) (.spT (.spC (.spT (.lf 12487814 12487814) (.lf 14095116 14998945)) (.spT (.lf 12430928 12430928) (.lf 14040164 14943993))) (.lf 18051709 19223857))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12374717 12374717) (.lf 13978350 14884108)) (.spT (.lf 12319169 12319169) (.lf 13937478 14829611))) (.lf 17947146 19119704)) (.spT (.spC (.spT (.lf 12264273 12264273) (.lf 13880758 14770531)) (.spT (.lf 12210016 12210016) (.lf 13826852 14716625))) (.lf 17842294 18997377))) (.spC (.spT (.spC (.spT (.lf 12156388 12156388) (.lf 13772866 14664291)) (.spT (.lf 12103378 12103378) (.lf 13725974 14604001))) (.lf 17738053 18893237)) (.spT (.spC (.spT (.lf 12050975 12050975) (.lf 13679147 14554585)) (.spT (.lf 11999170 11999170) (.lf 13625817 14494588))) (.lf 22342481 22342481)))) (.spC (.spC (.spT (.spC (.spT (.lf 11947950 11947950) (.lf 13579752 14443576)) (.spT (.lf 11897308 11897308) (.lf 13533359 14390556))) (.lf 22245021 22245021)) (.spT (.spC (.spT (.lf 11847232 11847232) (.lf 13484759 14339392)) (.spT (.lf 11797714 11797714) (.lf 13438825 14293458))) (.lf 22149905 22149905))) (.spC (.spT (.spC (.spT (.lf 11748744 11748744) (.lf 13393057 14242753)) (.spT (.lf 11700313 11700313) (.lf 13347391 14197087))) (.lf 22057054 22057054)) (.spT (.spC (.spT (.lf 11652413 11652413) (.lf 13295329 14139856)) (.spT (.lf 11605034 11605034) (.lf 13256378 14094413))) (.lf 21966393 21966393)))))) = true) :=
  ⟨c4_B0d_bot_s0_0, c4_B0d_sub_1, c4_B0d_bot_s0_1, c4_B0d_sub_3, c4_B0d_sub_4⟩
