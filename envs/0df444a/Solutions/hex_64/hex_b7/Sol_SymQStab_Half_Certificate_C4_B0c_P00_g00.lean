-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:37.062125+00:00
-- url     : https://prove2.me/submissions/669e91d5-d2f6-48ec-a5ab-f11678725353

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

theorem c4_B0c_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_1_p0 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 17172367 17873978) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p1 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 16453030 17149532) (.spC (.lf 16163817 16828184) (.spC (.lf 16005967 16670334) (.spC (.spT (.lf 12220559 12220559) (.lf 15974583 16623319)) (.spT (.lf 12147669 12147669) (.lf 15896734 16545471)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p2 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12076076 12076076) (.lf 15829136 16479069)) (.spT (.lf 12005744 12005744) (.lf 15767424 16409643))) (.spC (.spT (.lf 11936640 11936640) (.lf 15698069 16332691)) (.spT (.lf 11868733 11868733) (.lf 15636928 16271550)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p3 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11801992 11801992) (.lf 15561149 16195621)) (.spT (.lf 11736386 11736386) (.lf 15500482 16127371))) (.spC (.spT (.lf 11671888 11671888) (.lf 15440050 16066969)) (.spT (.lf 11608470 11608470) (.lf 15379855 15999249)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p4 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11546104 11546104) (.lf 15312877 15932212)) (.spT (.lf 11484765 11484765) (.lf 15253178 15872512))) (.spC (.spT (.lf 11424427 11424427) (.lf 15201104 15820381)) (.spT (.lf 11365066 11365066) (.lf 15141841 15753709)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p5 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11306659 11306659) (.lf 15082804 15694759)) (.spT (.lf 11249183 11249183) (.lf 15024002 15635957))) (.spC (.spT (.lf 11192615 11192615) (.lf 14972764 15577398)) (.spT (.lf 11136935 11136935) (.lf 14914391 15519024)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p6 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 33063747 34599675) (.spC (.lf 31772194 33178967) (.spC (.lf 31260240 32682527) (.spC (.lf 31031283 32438306) (.spC (.lf 30925219 32332242) (.lf 30925219 32332242)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p7 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 56765811 59810393) (.spC (.lf 55546233 58479945) (.spC (.lf 55003789 57937501) (.spC (.lf 54788931 57668928) (.lf 54788931 57668928))))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p8 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 103668515 110837917) (.spC (.lf 102453649 109420574) (.spC (.lf 101953387 108920312) (.lf 101953387 108920312)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p9 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 195568309 215185191) (.spC (.lf 194422401 213848299) (.lf 194422401 213848299))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p10 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 372022823 433439840) (.lf 372022823 433439840)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p11 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 698612429 912023641) (.lf 698612429 912023641)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_1_p12 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1269045038 2068443486) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_1 :
    evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17172367 17873978) (.spC (.spC (.lf 16453030 17149532) (.spC (.lf 16163817 16828184) (.spC (.lf 16005967 16670334) (.spC (.spT (.lf 12220559 12220559) (.lf 15974583 16623319)) (.spT (.lf 12147669 12147669) (.lf 15896734 16545471)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12076076 12076076) (.lf 15829136 16479069)) (.spT (.lf 12005744 12005744) (.lf 15767424 16409643))) (.spC (.spT (.lf 11936640 11936640) (.lf 15698069 16332691)) (.spT (.lf 11868733 11868733) (.lf 15636928 16271550)))) (.spC (.spC (.spT (.lf 11801992 11801992) (.lf 15561149 16195621)) (.spT (.lf 11736386 11736386) (.lf 15500482 16127371))) (.spC (.spT (.lf 11671888 11671888) (.lf 15440050 16066969)) (.spT (.lf 11608470 11608470) (.lf 15379855 15999249))))) (.spC (.spC (.spC (.spT (.lf 11546104 11546104) (.lf 15312877 15932212)) (.spT (.lf 11484765 11484765) (.lf 15253178 15872512))) (.spC (.spT (.lf 11424427 11424427) (.lf 15201104 15820381)) (.spT (.lf 11365066 11365066) (.lf 15141841 15753709)))) (.spC (.spC (.spT (.lf 11306659 11306659) (.lf 15082804 15694759)) (.spT (.lf 11249183 11249183) (.lf 15024002 15635957))) (.spC (.spT (.lf 11192615 11192615) (.lf 14972764 15577398)) (.spT (.lf 11136935 11136935) (.lf 14914391 15519024)))))))) (.spC (.lf 33063747 34599675) (.spC (.lf 31772194 33178967) (.spC (.lf 31260240 32682527) (.spC (.lf 31031283 32438306) (.spC (.lf 30925219 32332242) (.lf 30925219 32332242))))))) (.spC (.lf 56765811 59810393) (.spC (.lf 55546233 58479945) (.spC (.lf 55003789 57937501) (.spC (.lf 54788931 57668928) (.lf 54788931 57668928)))))) (.spC (.lf 103668515 110837917) (.spC (.lf 102453649 109420574) (.spC (.lf 101953387 108920312) (.lf 101953387 108920312))))) (.spC (.lf 195568309 215185191) (.spC (.lf 194422401 213848299) (.lf 194422401 213848299)))) (.spC (.lf 372022823 433439840) (.lf 372022823 433439840))) (.spC (.lf 698612429 912023641) (.lf 698612429 912023641))) (.lf 1269045038 2068443486)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B0c_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B0c_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B0c_sub_1_p2 c4_B0c_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B0c_sub_1_p4 c4_B0c_sub_1_p5)))) c4_B0c_sub_1_p6) c4_B0c_sub_1_p7) c4_B0c_sub_1_p8) c4_B0c_sub_1_p9) c4_B0c_sub_1_p10) c4_B0c_sub_1_p11) c4_B0c_sub_1_p12)

theorem c4_B0c_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0c_sub_3_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17709140 18433229) (.lf 17709140 18433229)) (.lf 17657409 18415985)) (.spC (.lf 25599019 26695536) (.lf 25599019 26695536))) (.spT (.lf 17804721 17804721) (.lf 21439046 22324555))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17599563 17599563) (.lf 21230791 22116706)) (.spT (.lf 17082379 17721914) (.lf 21024466 21910381))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16851510 17563930) (.lf 16851510 17563930)) (.lf 20840515 21715751)) (.spT (.spC (.lf 16703978 17407686) (.lf 16703978 17407686)) (.lf 20658059 21523159))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16493912 17178781) (.lf 16493912 17178781)) (.lf 20497289 21342293)) (.spT (.spC (.lf 16349651 16996236) (.lf 16301751 16948337)) (.lf 20318013 21163016))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14501708 14501708) (.lf 16216816 16863980)) (.spT (.lf 14417610 14417610) (.lf 16121795 16784796))) (.lf 20152936 20988757)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩ ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 15926520 16596392) (.spT (.lf 14253039 14253039) (.lf 15973179 16611945))) (.lf 19986221 20812235)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14172515 14172515) (.lf 15903186 16533594)) (.spT (.lf 14093132 14093132) (.lf 15818266 16448674))) (.lf 19840686 20656979)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14014865 14014865) (.lf 15748786 16370991)) (.spT (.lf 13937691 13937691) (.lf 15672187 16294392))) (.lf 19686283 20492926)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p8 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13861587 13861587) (.lf 15588682 16210425)) (.spT (.lf 13786532 13786532) (.lf 15512639 16126779))) (.lf 19543182 20340419)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p9 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13712502 13712502) (.lf 15444701 16050666)) (.spT (.lf 13639478 13639478) (.lf 15369213 15975179))) (.lf 19400531 20188258)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p10 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13567439 13567439) (.lf 15315267 15907943)) (.spT (.lf 13496365 13496365) (.lf 15241065 15833741))) (.lf 19258986 20046645)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_3_p11 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13426237 13426237) (.lf 15174143 15764055)) (.spT (.lf 13357035 13357035) (.lf 15100410 15697696))) (.lf 19137153 19906068)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17709140 18433229) (.lf 17709140 18433229)) (.lf 17657409 18415985)) (.spC (.lf 25599019 26695536) (.lf 25599019 26695536))) (.spT (.lf 17804721 17804721) (.lf 21439046 22324555))) (.spC (.spT (.lf 17599563 17599563) (.lf 21230791 22116706)) (.spT (.lf 17082379 17721914) (.lf 21024466 21910381)))) (.spC (.spC (.spT (.spC (.lf 16851510 17563930) (.lf 16851510 17563930)) (.lf 20840515 21715751)) (.spT (.spC (.lf 16703978 17407686) (.lf 16703978 17407686)) (.lf 20658059 21523159))) (.spC (.spT (.spC (.lf 16493912 17178781) (.lf 16493912 17178781)) (.lf 20497289 21342293)) (.spT (.spC (.lf 16349651 16996236) (.lf 16301751 16948337)) (.lf 20318013 21163016))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14501708 14501708) (.lf 16216816 16863980)) (.spT (.lf 14417610 14417610) (.lf 16121795 16784796))) (.lf 20152936 20988757)) (.spT (.spC (.lf 15926520 16596392) (.spT (.lf 14253039 14253039) (.lf 15973179 16611945))) (.lf 19986221 20812235))) (.spC (.spT (.spC (.spT (.lf 14172515 14172515) (.lf 15903186 16533594)) (.spT (.lf 14093132 14093132) (.lf 15818266 16448674))) (.lf 19840686 20656979)) (.spT (.spC (.spT (.lf 14014865 14014865) (.lf 15748786 16370991)) (.spT (.lf 13937691 13937691) (.lf 15672187 16294392))) (.lf 19686283 20492926)))) (.spC (.spC (.spT (.spC (.spT (.lf 13861587 13861587) (.lf 15588682 16210425)) (.spT (.lf 13786532 13786532) (.lf 15512639 16126779))) (.lf 19543182 20340419)) (.spT (.spC (.spT (.lf 13712502 13712502) (.lf 15444701 16050666)) (.spT (.lf 13639478 13639478) (.lf 15369213 15975179))) (.lf 19400531 20188258))) (.spC (.spT (.spC (.spT (.lf 13567439 13567439) (.lf 15315267 15907943)) (.spT (.lf 13496365 13496365) (.lf 15241065 15833741))) (.lf 19258986 20046645)) (.spT (.spC (.spT (.lf 13426237 13426237) (.lf 15174143 15764055)) (.spT (.lf 13357035 13357035) (.lf 15100410 15697696))) (.lf 19137153 19906068)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B0c_sub_3_p0 c4_B0c_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩) (by decide +kernel) c4_B0c_sub_3_p2 c4_B0c_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩) (by decide +kernel) c4_B0c_sub_3_p4 c4_B0c_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩) (by decide +kernel) c4_B0c_sub_3_p6 c4_B0c_sub_3_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩) (by decide +kernel) c4_B0c_sub_3_p8 c4_B0c_sub_3_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩) (by decide +kernel) c4_B0c_sub_3_p10 c4_B0c_sub_3_p11))))

private theorem c4_B0c_sub_4_p0 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13288742 13288742) (.lf 15032122 15625886)) (.spT (.lf 13221340 13221340) (.lf 14973574 15552701))) (.lf 18994960 19766397)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p1 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13154811 13154811) (.lf 14907893 15492526)) (.spT (.lf 13089138 13089138) (.lf 14835172 15419805))) (.lf 18874739 19636928)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p2 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13024305 13024305) (.lf 14777438 15354033)) (.spT (.lf 12960296 12960296) (.lf 14705212 15296252))) (.lf 18746149 19499090)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p3 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12897095 12897095) (.lf 14654111 15231608)) (.spT (.lf 12834686 12834686) (.lf 14596980 15167336))) (.lf 18627560 19380501)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12773056 12773056) (.lf 14533052 15102474)) (.spT (.lf 12712189 12712189) (.lf 14476282 15045704))) (.lf 18509758 19253514)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p5 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12652071 12652071) (.lf 14418383 14976348)) (.spT (.lf 12592689 12592689) (.lf 14362253 14920219))) (.lf 18392664 19136420)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p6 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12534029 12534029) (.lf 14306244 14861537)) (.spT (.lf 12476078 12476078) (.lf 14243467 14791785))) (.lf 18285208 19019904)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p7 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12418822 12418822) (.lf 14187991 14733462)) (.spT (.lf 12362251 12362251) (.lf 14132515 14677986))) (.lf 18178381 18895273)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p8 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12306350 12306350) (.lf 14090880 14625449)) (.spT (.lf 12251109 12251109) (.lf 14035998 14570567))) (.lf 22524639 22524639)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p9 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12196516 12196516) (.lf 13981277 14512944)) (.spT (.lf 12142559 12142559) (.lf 13926716 14465203))) (.lf 22420214 22420214)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p10 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12089227 12089227) (.lf 13876811 14409690)) (.spT (.lf 12036510 12036510) (.lf 13822842 14355721))) (.lf 22318380 22318380)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p11 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11984397 11984397) (.lf 13775619 14296057)) (.spT (.lf 11932877 11932877) (.lf 13721965 14249110))) (.lf 22219045 22219045)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p12 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11881941 11881941) (.lf 13681895 14200912)) (.spT (.lf 11831578 11831578) (.lf 13628503 14147520))) (.lf 22122123 22122123)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p13 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11781779 11781779) (.lf 13575422 14093214)) (.spT (.lf 11732535 11732535) (.lf 13522341 14040133))) (.lf 22027533 22027533)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p14 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11683835 11683835) (.lf 13487214 13993450)) (.spT (.lf 11635672 11635672) (.lf 13441227 13947463))) (.lf 21935195 21935195)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_4_p15 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11588036 11588036) (.lf 13388799 13899842)) (.spT (.lf 11540919 11540919) (.lf 13349574 13854080))) (.lf 21845034 21845034)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_4 :
    evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13288742 13288742) (.lf 15032122 15625886)) (.spT (.lf 13221340 13221340) (.lf 14973574 15552701))) (.lf 18994960 19766397)) (.spT (.spC (.spT (.lf 13154811 13154811) (.lf 14907893 15492526)) (.spT (.lf 13089138 13089138) (.lf 14835172 15419805))) (.lf 18874739 19636928))) (.spC (.spT (.spC (.spT (.lf 13024305 13024305) (.lf 14777438 15354033)) (.spT (.lf 12960296 12960296) (.lf 14705212 15296252))) (.lf 18746149 19499090)) (.spT (.spC (.spT (.lf 12897095 12897095) (.lf 14654111 15231608)) (.spT (.lf 12834686 12834686) (.lf 14596980 15167336))) (.lf 18627560 19380501)))) (.spC (.spC (.spT (.spC (.spT (.lf 12773056 12773056) (.lf 14533052 15102474)) (.spT (.lf 12712189 12712189) (.lf 14476282 15045704))) (.lf 18509758 19253514)) (.spT (.spC (.spT (.lf 12652071 12652071) (.lf 14418383 14976348)) (.spT (.lf 12592689 12592689) (.lf 14362253 14920219))) (.lf 18392664 19136420))) (.spC (.spT (.spC (.spT (.lf 12534029 12534029) (.lf 14306244 14861537)) (.spT (.lf 12476078 12476078) (.lf 14243467 14791785))) (.lf 18285208 19019904)) (.spT (.spC (.spT (.lf 12418822 12418822) (.lf 14187991 14733462)) (.spT (.lf 12362251 12362251) (.lf 14132515 14677986))) (.lf 18178381 18895273))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12306350 12306350) (.lf 14090880 14625449)) (.spT (.lf 12251109 12251109) (.lf 14035998 14570567))) (.lf 22524639 22524639)) (.spT (.spC (.spT (.lf 12196516 12196516) (.lf 13981277 14512944)) (.spT (.lf 12142559 12142559) (.lf 13926716 14465203))) (.lf 22420214 22420214))) (.spC (.spT (.spC (.spT (.lf 12089227 12089227) (.lf 13876811 14409690)) (.spT (.lf 12036510 12036510) (.lf 13822842 14355721))) (.lf 22318380 22318380)) (.spT (.spC (.spT (.lf 11984397 11984397) (.lf 13775619 14296057)) (.spT (.lf 11932877 11932877) (.lf 13721965 14249110))) (.lf 22219045 22219045)))) (.spC (.spC (.spT (.spC (.spT (.lf 11881941 11881941) (.lf 13681895 14200912)) (.spT (.lf 11831578 11831578) (.lf 13628503 14147520))) (.lf 22122123 22122123)) (.spT (.spC (.spT (.lf 11781779 11781779) (.lf 13575422 14093214)) (.spT (.lf 11732535 11732535) (.lf 13522341 14040133))) (.lf 22027533 22027533))) (.spC (.spT (.spC (.spT (.lf 11683835 11683835) (.lf 13487214 13993450)) (.spT (.lf 11635672 11635672) (.lf 13441227 13947463))) (.lf 21935195 21935195)) (.spT (.spC (.spT (.lf 11588036 11588036) (.lf 13388799 13899842)) (.spT (.lf 11540919 11540919) (.lf 13349574 13854080))) (.lf 21845034 21845034)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p0 c4_B0c_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p2 c4_B0c_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p4 c4_B0c_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p6 c4_B0c_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p8 c4_B0c_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p10 c4_B0c_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p12 c4_B0c_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B0c_sub_4_p14 c4_B0c_sub_4_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17172367 17873978) (.spC (.spC (.lf 16453030 17149532) (.spC (.lf 16163817 16828184) (.spC (.lf 16005967 16670334) (.spC (.spT (.lf 12220559 12220559) (.lf 15974583 16623319)) (.spT (.lf 12147669 12147669) (.lf 15896734 16545471)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12076076 12076076) (.lf 15829136 16479069)) (.spT (.lf 12005744 12005744) (.lf 15767424 16409643))) (.spC (.spT (.lf 11936640 11936640) (.lf 15698069 16332691)) (.spT (.lf 11868733 11868733) (.lf 15636928 16271550)))) (.spC (.spC (.spT (.lf 11801992 11801992) (.lf 15561149 16195621)) (.spT (.lf 11736386 11736386) (.lf 15500482 16127371))) (.spC (.spT (.lf 11671888 11671888) (.lf 15440050 16066969)) (.spT (.lf 11608470 11608470) (.lf 15379855 15999249))))) (.spC (.spC (.spC (.spT (.lf 11546104 11546104) (.lf 15312877 15932212)) (.spT (.lf 11484765 11484765) (.lf 15253178 15872512))) (.spC (.spT (.lf 11424427 11424427) (.lf 15201104 15820381)) (.spT (.lf 11365066 11365066) (.lf 15141841 15753709)))) (.spC (.spC (.spT (.lf 11306659 11306659) (.lf 15082804 15694759)) (.spT (.lf 11249183 11249183) (.lf 15024002 15635957))) (.spC (.spT (.lf 11192615 11192615) (.lf 14972764 15577398)) (.spT (.lf 11136935 11136935) (.lf 14914391 15519024)))))))) (.spC (.lf 33063747 34599675) (.spC (.lf 31772194 33178967) (.spC (.lf 31260240 32682527) (.spC (.lf 31031283 32438306) (.spC (.lf 30925219 32332242) (.lf 30925219 32332242))))))) (.spC (.lf 56765811 59810393) (.spC (.lf 55546233 58479945) (.spC (.lf 55003789 57937501) (.spC (.lf 54788931 57668928) (.lf 54788931 57668928)))))) (.spC (.lf 103668515 110837917) (.spC (.lf 102453649 109420574) (.spC (.lf 101953387 108920312) (.lf 101953387 108920312))))) (.spC (.lf 195568309 215185191) (.spC (.lf 194422401 213848299) (.lf 194422401 213848299)))) (.spC (.lf 372022823 433439840) (.lf 372022823 433439840))) (.spC (.lf 698612429 912023641) (.lf 698612429 912023641))) (.lf 1269045038 2068443486)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17709140 18433229) (.lf 17709140 18433229)) (.lf 17657409 18415985)) (.spC (.lf 25599019 26695536) (.lf 25599019 26695536))) (.spT (.lf 17804721 17804721) (.lf 21439046 22324555))) (.spC (.spT (.lf 17599563 17599563) (.lf 21230791 22116706)) (.spT (.lf 17082379 17721914) (.lf 21024466 21910381)))) (.spC (.spC (.spT (.spC (.lf 16851510 17563930) (.lf 16851510 17563930)) (.lf 20840515 21715751)) (.spT (.spC (.lf 16703978 17407686) (.lf 16703978 17407686)) (.lf 20658059 21523159))) (.spC (.spT (.spC (.lf 16493912 17178781) (.lf 16493912 17178781)) (.lf 20497289 21342293)) (.spT (.spC (.lf 16349651 16996236) (.lf 16301751 16948337)) (.lf 20318013 21163016))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14501708 14501708) (.lf 16216816 16863980)) (.spT (.lf 14417610 14417610) (.lf 16121795 16784796))) (.lf 20152936 20988757)) (.spT (.spC (.lf 15926520 16596392) (.spT (.lf 14253039 14253039) (.lf 15973179 16611945))) (.lf 19986221 20812235))) (.spC (.spT (.spC (.spT (.lf 14172515 14172515) (.lf 15903186 16533594)) (.spT (.lf 14093132 14093132) (.lf 15818266 16448674))) (.lf 19840686 20656979)) (.spT (.spC (.spT (.lf 14014865 14014865) (.lf 15748786 16370991)) (.spT (.lf 13937691 13937691) (.lf 15672187 16294392))) (.lf 19686283 20492926)))) (.spC (.spC (.spT (.spC (.spT (.lf 13861587 13861587) (.lf 15588682 16210425)) (.spT (.lf 13786532 13786532) (.lf 15512639 16126779))) (.lf 19543182 20340419)) (.spT (.spC (.spT (.lf 13712502 13712502) (.lf 15444701 16050666)) (.spT (.lf 13639478 13639478) (.lf 15369213 15975179))) (.lf 19400531 20188258))) (.spC (.spT (.spC (.spT (.lf 13567439 13567439) (.lf 15315267 15907943)) (.spT (.lf 13496365 13496365) (.lf 15241065 15833741))) (.lf 19258986 20046645)) (.spT (.spC (.spT (.lf 13426237 13426237) (.lf 15174143 15764055)) (.spT (.lf 13357035 13357035) (.lf 15100410 15697696))) (.lf 19137153 19906068)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13288742 13288742) (.lf 15032122 15625886)) (.spT (.lf 13221340 13221340) (.lf 14973574 15552701))) (.lf 18994960 19766397)) (.spT (.spC (.spT (.lf 13154811 13154811) (.lf 14907893 15492526)) (.spT (.lf 13089138 13089138) (.lf 14835172 15419805))) (.lf 18874739 19636928))) (.spC (.spT (.spC (.spT (.lf 13024305 13024305) (.lf 14777438 15354033)) (.spT (.lf 12960296 12960296) (.lf 14705212 15296252))) (.lf 18746149 19499090)) (.spT (.spC (.spT (.lf 12897095 12897095) (.lf 14654111 15231608)) (.spT (.lf 12834686 12834686) (.lf 14596980 15167336))) (.lf 18627560 19380501)))) (.spC (.spC (.spT (.spC (.spT (.lf 12773056 12773056) (.lf 14533052 15102474)) (.spT (.lf 12712189 12712189) (.lf 14476282 15045704))) (.lf 18509758 19253514)) (.spT (.spC (.spT (.lf 12652071 12652071) (.lf 14418383 14976348)) (.spT (.lf 12592689 12592689) (.lf 14362253 14920219))) (.lf 18392664 19136420))) (.spC (.spT (.spC (.spT (.lf 12534029 12534029) (.lf 14306244 14861537)) (.spT (.lf 12476078 12476078) (.lf 14243467 14791785))) (.lf 18285208 19019904)) (.spT (.spC (.spT (.lf 12418822 12418822) (.lf 14187991 14733462)) (.spT (.lf 12362251 12362251) (.lf 14132515 14677986))) (.lf 18178381 18895273))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12306350 12306350) (.lf 14090880 14625449)) (.spT (.lf 12251109 12251109) (.lf 14035998 14570567))) (.lf 22524639 22524639)) (.spT (.spC (.spT (.lf 12196516 12196516) (.lf 13981277 14512944)) (.spT (.lf 12142559 12142559) (.lf 13926716 14465203))) (.lf 22420214 22420214))) (.spC (.spT (.spC (.spT (.lf 12089227 12089227) (.lf 13876811 14409690)) (.spT (.lf 12036510 12036510) (.lf 13822842 14355721))) (.lf 22318380 22318380)) (.spT (.spC (.spT (.lf 11984397 11984397) (.lf 13775619 14296057)) (.spT (.lf 11932877 11932877) (.lf 13721965 14249110))) (.lf 22219045 22219045)))) (.spC (.spC (.spT (.spC (.spT (.lf 11881941 11881941) (.lf 13681895 14200912)) (.spT (.lf 11831578 11831578) (.lf 13628503 14147520))) (.lf 22122123 22122123)) (.spT (.spC (.spT (.lf 11781779 11781779) (.lf 13575422 14093214)) (.spT (.lf 11732535 11732535) (.lf 13522341 14040133))) (.lf 22027533 22027533))) (.spC (.spT (.spC (.spT (.lf 11683835 11683835) (.lf 13487214 13993450)) (.spT (.lf 11635672 11635672) (.lf 13441227 13947463))) (.lf 21935195 21935195)) (.spT (.spC (.spT (.lf 11588036 11588036) (.lf 13388799 13899842)) (.spT (.lf 11540919 11540919) (.lf 13349574 13854080))) (.lf 21845034 21845034)))))) = true) :=
  ⟨c4_B0c_bot_s0_0, c4_B0c_sub_1, c4_B0c_bot_s0_1, c4_B0c_sub_3, c4_B0c_sub_4⟩
