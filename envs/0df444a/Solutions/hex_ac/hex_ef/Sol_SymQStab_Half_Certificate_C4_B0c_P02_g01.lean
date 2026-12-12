-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:26.628946+00:00
-- url     : https://prove2.me/submissions/68943c0a-5d71-49dd-8666-19df7c7f8e42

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

private theorem c4_B0c_sub_40_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11033380 11033380) (.lf 12026164 12376149)) (.spT (.lf 11011830 11011830) (.lf 12014408 12364393))) (.lf 16893184 16893184)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10990390 10990390) (.lf 11991000 12341209)) (.spT (.lf 10969058 10969058) (.lf 11967557 12317766))) (.lf 16854704 16854704)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21589659 21589659) (.lf 23560849 24308755)) (.spT (.lf 21554699 21554699) (.lf 23514786 24274209))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10947834 10947834) (.lf 11956704 12300601)) (.spT (.lf 10926718 10926718) (.lf 11927626 12277339))) (.lf 16816646 16816646)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10905707 10905707) (.lf 11904364 12264738)) (.spT (.lf 10884802 10884802) (.lf 11886960 12235732))) (.lf 16779005 16779005)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21520153 21520153) (.lf 23491912 24241524)) (.spT (.lf 21486015 21486015) (.lf 23457484 24207095))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10864001 10864001) (.lf 11875332 12206400)) (.spT (.lf 10843304 10843304) (.lf 11852183 12194825))) (.lf 16741773 16741773)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10822711 10822711) (.lf 11829034 12171899)) (.spT (.lf 10802219 10802219) (.lf 11805953 12148818))) (.lf 16704945 16704945)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21452279 21452279) (.lf 23434620 24174537)) (.spT (.lf 21418939 21418939) (.lf 23411757 24151674))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10781829 10781829) (.lf 11792656 12129427)) (.spT (.lf 10761540 10761540) (.lf 11769646 12106417))) (.lf 16668515 16668515)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10741350 10741350) (.lf 11746681 12092837)) (.spT (.lf 10721260 10721260) (.lf 11735198 12069872))) (.lf 16632476 16632476)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_40_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21385989 21385989) (.lf 23377462 24121460)) (.spT (.lf 21353423 21353423) (.lf 23343285 24087283))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_40 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11033380 11033380) (.lf 12026164 12376149)) (.spT (.lf 11011830 11011830) (.lf 12014408 12364393))) (.lf 16893184 16893184)) (.spT (.spC (.spT (.lf 10990390 10990390) (.lf 11991000 12341209)) (.spT (.lf 10969058 10969058) (.lf 11967557 12317766))) (.lf 16854704 16854704))) (.spC (.spT (.lf 21589659 21589659) (.lf 23560849 24308755)) (.spT (.lf 21554699 21554699) (.lf 23514786 24274209)))) (.spT (.spC (.spT (.spC (.spT (.lf 10947834 10947834) (.lf 11956704 12300601)) (.spT (.lf 10926718 10926718) (.lf 11927626 12277339))) (.lf 16816646 16816646)) (.spT (.spC (.spT (.lf 10905707 10905707) (.lf 11904364 12264738)) (.spT (.lf 10884802 10884802) (.lf 11886960 12235732))) (.lf 16779005 16779005))) (.spC (.spT (.lf 21520153 21520153) (.lf 23491912 24241524)) (.spT (.lf 21486015 21486015) (.lf 23457484 24207095))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10864001 10864001) (.lf 11875332 12206400)) (.spT (.lf 10843304 10843304) (.lf 11852183 12194825))) (.lf 16741773 16741773)) (.spT (.spC (.spT (.lf 10822711 10822711) (.lf 11829034 12171899)) (.spT (.lf 10802219 10802219) (.lf 11805953 12148818))) (.lf 16704945 16704945))) (.spC (.spT (.lf 21452279 21452279) (.lf 23434620 24174537)) (.spT (.lf 21418939 21418939) (.lf 23411757 24151674)))) (.spT (.spC (.spT (.spC (.spT (.lf 10781829 10781829) (.lf 11792656 12129427)) (.spT (.lf 10761540 10761540) (.lf 11769646 12106417))) (.lf 16668515 16668515)) (.spT (.spC (.spT (.lf 10741350 10741350) (.lf 11746681 12092837)) (.spT (.lf 10721260 10721260) (.lf 11735198 12069872))) (.lf 16632476 16632476))) (.spC (.spT (.lf 21385989 21385989) (.lf 23377462 24121460)) (.spT (.lf 21353423 21353423) (.lf 23343285 24087283)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩) (by decide +kernel) c4_B0c_sub_40_p0 c4_B0c_sub_40_p1) c4_B0c_sub_40_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩) (by decide +kernel) c4_B0c_sub_40_p3 c4_B0c_sub_40_p4) c4_B0c_sub_40_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩) (by decide +kernel) c4_B0c_sub_40_p6 c4_B0c_sub_40_p7) c4_B0c_sub_40_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩) (by decide +kernel) c4_B0c_sub_40_p9 c4_B0c_sub_40_p10) c4_B0c_sub_40_p11)))

private theorem c4_B0c_sub_41_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10701269 10701269) (.lf 11710617 12052944)) (.spT (.lf 10681375 10681375) (.lf 11687723 12030049))) (.lf 16596823 16596823)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10661578 10661578) (.lf 11676365 12012004)) (.spT (.lf 10641877 10641877) (.lf 11653515 11989154))) (.lf 16561550 16561550)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21321234 21321234) (.lf 23311834 24052848)) (.spT (.lf 21289418 21289418) (.lf 23289091 24018733))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10622273 10622273) (.lf 11630809 11967290)) (.spT (.lf 10602763 10602763) (.lf 11619418 11955898))) (.lf 16526652 16526652)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10583347 10583347) (.lf 11596746 11931128)) (.spT (.lf 10564025 10564025) (.lf 11585376 11919758))) (.lf 16492122 16492122)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21257969 21257969) (.lf 23257289 23986274)) (.spT (.lf 21226880 21226880) (.lf 23234599 23963584))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10544796 10544796) (.lf 11558779 11893844)) (.spT (.lf 10525659 10525659) (.lf 11547447 11882511))) (.lf 16457956 16457956)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10506613 10506613) (.lf 11519364 11854610)) (.spT (.lf 10487659 10487659) (.lf 11508060 11843306))) (.lf 16424148 16424148)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21196148 21196148) (.lf 23189175 23931224)) (.spT (.lf 21165766 21165766) (.lf 23166551 23897289))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10468794 10468794) (.lf 11483495 11817024)) (.spT (.lf 10450019 10450019) (.lf 11472292 11800219))) (.lf 16390693 16390693)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10431334 10431334) (.lf 11449950 11783683)) (.spT (.lf 10412736 10412736) (.lf 11433194 11761342))) (.lf 16357585 16357585)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_41_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21135730 21135730) (.lf 23148363 23876337)) (.spT (.lf 21106034 21106034) (.lf 23114438 23842412))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_41 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10701269 10701269) (.lf 11710617 12052944)) (.spT (.lf 10681375 10681375) (.lf 11687723 12030049))) (.lf 16596823 16596823)) (.spT (.spC (.spT (.lf 10661578 10661578) (.lf 11676365 12012004)) (.spT (.lf 10641877 10641877) (.lf 11653515 11989154))) (.lf 16561550 16561550))) (.spC (.spT (.lf 21321234 21321234) (.lf 23311834 24052848)) (.spT (.lf 21289418 21289418) (.lf 23289091 24018733)))) (.spT (.spC (.spT (.spC (.spT (.lf 10622273 10622273) (.lf 11630809 11967290)) (.spT (.lf 10602763 10602763) (.lf 11619418 11955898))) (.lf 16526652 16526652)) (.spT (.spC (.spT (.lf 10583347 10583347) (.lf 11596746 11931128)) (.spT (.lf 10564025 10564025) (.lf 11585376 11919758))) (.lf 16492122 16492122))) (.spC (.spT (.lf 21257969 21257969) (.lf 23257289 23986274)) (.spT (.lf 21226880 21226880) (.lf 23234599 23963584))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10544796 10544796) (.lf 11558779 11893844)) (.spT (.lf 10525659 10525659) (.lf 11547447 11882511))) (.lf 16457956 16457956)) (.spT (.spC (.spT (.lf 10506613 10506613) (.lf 11519364 11854610)) (.spT (.lf 10487659 10487659) (.lf 11508060 11843306))) (.lf 16424148 16424148))) (.spC (.spT (.lf 21196148 21196148) (.lf 23189175 23931224)) (.spT (.lf 21165766 21165766) (.lf 23166551 23897289)))) (.spT (.spC (.spT (.spC (.spT (.lf 10468794 10468794) (.lf 11483495 11817024)) (.spT (.lf 10450019 10450019) (.lf 11472292 11800219))) (.lf 16390693 16390693)) (.spT (.spC (.spT (.lf 10431334 10431334) (.lf 11449950 11783683)) (.spT (.lf 10412736 10412736) (.lf 11433194 11761342))) (.lf 16357585 16357585))) (.spC (.spT (.lf 21135730 21135730) (.lf 23148363 23876337)) (.spT (.lf 21106034 21106034) (.lf 23114438 23842412)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩) (by decide +kernel) c4_B0c_sub_41_p0 c4_B0c_sub_41_p1) c4_B0c_sub_41_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩) (by decide +kernel) c4_B0c_sub_41_p3 c4_B0c_sub_41_p4) c4_B0c_sub_41_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩) (by decide +kernel) c4_B0c_sub_41_p6 c4_B0c_sub_41_p7) c4_B0c_sub_41_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩) (by decide +kernel) c4_B0c_sub_41_p9 c4_B0c_sub_41_p10) c4_B0c_sub_41_p11)))

private theorem c4_B0c_sub_42_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10394226 10394226) (.lf 11417682 11743462)) (.spT (.lf 10375804 10375804) (.lf 11395447 11726786))) (.lf 16324821 16324821)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10357467 10357467) (.lf 11384308 11709078)) (.spT (.lf 10339217 10339217) (.lf 11367664 11692435))) (.lf 16292394 16292394)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21076674 21076674) (.lf 23081249 23811098)) (.spT (.lf 21047644 21047644) (.lf 23069979 23788557))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10321052 10321052) (.lf 11345489 11669795)) (.spT (.lf 10302971 10302971) (.lf 11328893 11653200))) (.lf 16260301 16260301)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10284974 10284974) (.lf 11312244 11636735)) (.spT (.lf 10267061 10267061) (.lf 11290172 11614663))) (.lf 16228535 16228535)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21018941 21018941) (.lf 23036235 23760864)) (.spT (.lf 20990558 20990558) (.lf 23013760 23727152))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10249231 10249231) (.lf 11277189 11597866)) (.spT (.lf 10231483 10231483) (.lf 11266176 11586853))) (.lf 16197094 16197094)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10213817 10213817) (.lf 11245050 11565999)) (.spT (.lf 10196232 10196232) (.lf 11228618 11549567))) (.lf 16165972 16165972)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20962492 20962492) (.lf 22982167 23699429)) (.spT (.lf 20934738 20934738) (.lf 22959745 23677007))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10178727 10178727) (.lf 11210848 11531532)) (.spT (.lf 10161303 10161303) (.lf 11194482 11515166))) (.lf 16135164 16135164)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10143958 10143958) (.lf 11178090 11493500)) (.spT (.lf 10126692 10126692) (.lf 11161763 11477174))) (.lf 16104667 16104667)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_42_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20907292 20907292) (.lf 22928149 23645180)) (.spT (.lf 20880149 20880149) (.lf 22905758 23622789))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_42 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10394226 10394226) (.lf 11417682 11743462)) (.spT (.lf 10375804 10375804) (.lf 11395447 11726786))) (.lf 16324821 16324821)) (.spT (.spC (.spT (.lf 10357467 10357467) (.lf 11384308 11709078)) (.spT (.lf 10339217 10339217) (.lf 11367664 11692435))) (.lf 16292394 16292394))) (.spC (.spT (.lf 21076674 21076674) (.lf 23081249 23811098)) (.spT (.lf 21047644 21047644) (.lf 23069979 23788557)))) (.spT (.spC (.spT (.spC (.spT (.lf 10321052 10321052) (.lf 11345489 11669795)) (.spT (.lf 10302971 10302971) (.lf 11328893 11653200))) (.lf 16260301 16260301)) (.spT (.spC (.spT (.lf 10284974 10284974) (.lf 11312244 11636735)) (.spT (.lf 10267061 10267061) (.lf 11290172 11614663))) (.lf 16228535 16228535))) (.spC (.spT (.lf 21018941 21018941) (.lf 23036235 23760864)) (.spT (.lf 20990558 20990558) (.lf 23013760 23727152))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10249231 10249231) (.lf 11277189 11597866)) (.spT (.lf 10231483 10231483) (.lf 11266176 11586853))) (.lf 16197094 16197094)) (.spT (.spC (.spT (.lf 10213817 10213817) (.lf 11245050 11565999)) (.spT (.lf 10196232 10196232) (.lf 11228618 11549567))) (.lf 16165972 16165972))) (.spC (.spT (.lf 20962492 20962492) (.lf 22982167 23699429)) (.spT (.lf 20934738 20934738) (.lf 22959745 23677007)))) (.spT (.spC (.spT (.spC (.spT (.lf 10178727 10178727) (.lf 11210848 11531532)) (.spT (.lf 10161303 10161303) (.lf 11194482 11515166))) (.lf 16135164 16135164)) (.spT (.spC (.spT (.lf 10143958 10143958) (.lf 11178090 11493500)) (.spT (.lf 10126692 10126692) (.lf 11161763 11477174))) (.lf 16104667 16104667))) (.spC (.spT (.lf 20907292 20907292) (.lf 22928149 23645180)) (.spT (.lf 20880149 20880149) (.lf 22905758 23622789)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩) (by decide +kernel) c4_B0c_sub_42_p0 c4_B0c_sub_42_p1) c4_B0c_sub_42_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩) (by decide +kernel) c4_B0c_sub_42_p3 c4_B0c_sub_42_p4) c4_B0c_sub_42_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩) (by decide +kernel) c4_B0c_sub_42_p6 c4_B0c_sub_42_p7) c4_B0c_sub_42_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩) (by decide +kernel) c4_B0c_sub_42_p9 c4_B0c_sub_42_p10) c4_B0c_sub_42_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11033380 11033380) (.lf 12026164 12376149)) (.spT (.lf 11011830 11011830) (.lf 12014408 12364393))) (.lf 16893184 16893184)) (.spT (.spC (.spT (.lf 10990390 10990390) (.lf 11991000 12341209)) (.spT (.lf 10969058 10969058) (.lf 11967557 12317766))) (.lf 16854704 16854704))) (.spC (.spT (.lf 21589659 21589659) (.lf 23560849 24308755)) (.spT (.lf 21554699 21554699) (.lf 23514786 24274209)))) (.spT (.spC (.spT (.spC (.spT (.lf 10947834 10947834) (.lf 11956704 12300601)) (.spT (.lf 10926718 10926718) (.lf 11927626 12277339))) (.lf 16816646 16816646)) (.spT (.spC (.spT (.lf 10905707 10905707) (.lf 11904364 12264738)) (.spT (.lf 10884802 10884802) (.lf 11886960 12235732))) (.lf 16779005 16779005))) (.spC (.spT (.lf 21520153 21520153) (.lf 23491912 24241524)) (.spT (.lf 21486015 21486015) (.lf 23457484 24207095))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10864001 10864001) (.lf 11875332 12206400)) (.spT (.lf 10843304 10843304) (.lf 11852183 12194825))) (.lf 16741773 16741773)) (.spT (.spC (.spT (.lf 10822711 10822711) (.lf 11829034 12171899)) (.spT (.lf 10802219 10802219) (.lf 11805953 12148818))) (.lf 16704945 16704945))) (.spC (.spT (.lf 21452279 21452279) (.lf 23434620 24174537)) (.spT (.lf 21418939 21418939) (.lf 23411757 24151674)))) (.spT (.spC (.spT (.spC (.spT (.lf 10781829 10781829) (.lf 11792656 12129427)) (.spT (.lf 10761540 10761540) (.lf 11769646 12106417))) (.lf 16668515 16668515)) (.spT (.spC (.spT (.lf 10741350 10741350) (.lf 11746681 12092837)) (.spT (.lf 10721260 10721260) (.lf 11735198 12069872))) (.lf 16632476 16632476))) (.spC (.spT (.lf 21385989 21385989) (.lf 23377462 24121460)) (.spT (.lf 21353423 21353423) (.lf 23343285 24087283)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10701269 10701269) (.lf 11710617 12052944)) (.spT (.lf 10681375 10681375) (.lf 11687723 12030049))) (.lf 16596823 16596823)) (.spT (.spC (.spT (.lf 10661578 10661578) (.lf 11676365 12012004)) (.spT (.lf 10641877 10641877) (.lf 11653515 11989154))) (.lf 16561550 16561550))) (.spC (.spT (.lf 21321234 21321234) (.lf 23311834 24052848)) (.spT (.lf 21289418 21289418) (.lf 23289091 24018733)))) (.spT (.spC (.spT (.spC (.spT (.lf 10622273 10622273) (.lf 11630809 11967290)) (.spT (.lf 10602763 10602763) (.lf 11619418 11955898))) (.lf 16526652 16526652)) (.spT (.spC (.spT (.lf 10583347 10583347) (.lf 11596746 11931128)) (.spT (.lf 10564025 10564025) (.lf 11585376 11919758))) (.lf 16492122 16492122))) (.spC (.spT (.lf 21257969 21257969) (.lf 23257289 23986274)) (.spT (.lf 21226880 21226880) (.lf 23234599 23963584))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10544796 10544796) (.lf 11558779 11893844)) (.spT (.lf 10525659 10525659) (.lf 11547447 11882511))) (.lf 16457956 16457956)) (.spT (.spC (.spT (.lf 10506613 10506613) (.lf 11519364 11854610)) (.spT (.lf 10487659 10487659) (.lf 11508060 11843306))) (.lf 16424148 16424148))) (.spC (.spT (.lf 21196148 21196148) (.lf 23189175 23931224)) (.spT (.lf 21165766 21165766) (.lf 23166551 23897289)))) (.spT (.spC (.spT (.spC (.spT (.lf 10468794 10468794) (.lf 11483495 11817024)) (.spT (.lf 10450019 10450019) (.lf 11472292 11800219))) (.lf 16390693 16390693)) (.spT (.spC (.spT (.lf 10431334 10431334) (.lf 11449950 11783683)) (.spT (.lf 10412736 10412736) (.lf 11433194 11761342))) (.lf 16357585 16357585))) (.spC (.spT (.lf 21135730 21135730) (.lf 23148363 23876337)) (.spT (.lf 21106034 21106034) (.lf 23114438 23842412)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10394226 10394226) (.lf 11417682 11743462)) (.spT (.lf 10375804 10375804) (.lf 11395447 11726786))) (.lf 16324821 16324821)) (.spT (.spC (.spT (.lf 10357467 10357467) (.lf 11384308 11709078)) (.spT (.lf 10339217 10339217) (.lf 11367664 11692435))) (.lf 16292394 16292394))) (.spC (.spT (.lf 21076674 21076674) (.lf 23081249 23811098)) (.spT (.lf 21047644 21047644) (.lf 23069979 23788557)))) (.spT (.spC (.spT (.spC (.spT (.lf 10321052 10321052) (.lf 11345489 11669795)) (.spT (.lf 10302971 10302971) (.lf 11328893 11653200))) (.lf 16260301 16260301)) (.spT (.spC (.spT (.lf 10284974 10284974) (.lf 11312244 11636735)) (.spT (.lf 10267061 10267061) (.lf 11290172 11614663))) (.lf 16228535 16228535))) (.spC (.spT (.lf 21018941 21018941) (.lf 23036235 23760864)) (.spT (.lf 20990558 20990558) (.lf 23013760 23727152))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10249231 10249231) (.lf 11277189 11597866)) (.spT (.lf 10231483 10231483) (.lf 11266176 11586853))) (.lf 16197094 16197094)) (.spT (.spC (.spT (.lf 10213817 10213817) (.lf 11245050 11565999)) (.spT (.lf 10196232 10196232) (.lf 11228618 11549567))) (.lf 16165972 16165972))) (.spC (.spT (.lf 20962492 20962492) (.lf 22982167 23699429)) (.spT (.lf 20934738 20934738) (.lf 22959745 23677007)))) (.spT (.spC (.spT (.spC (.spT (.lf 10178727 10178727) (.lf 11210848 11531532)) (.spT (.lf 10161303 10161303) (.lf 11194482 11515166))) (.lf 16135164 16135164)) (.spT (.spC (.spT (.lf 10143958 10143958) (.lf 11178090 11493500)) (.spT (.lf 10126692 10126692) (.lf 11161763 11477174))) (.lf 16104667 16104667))) (.spC (.spT (.lf 20907292 20907292) (.lf 22928149 23645180)) (.spT (.lf 20880149 20880149) (.lf 22905758 23622789)))))) = true) :=
  ⟨c4_B0c_sub_40, c4_B0c_sub_41, c4_B0c_sub_42⟩
