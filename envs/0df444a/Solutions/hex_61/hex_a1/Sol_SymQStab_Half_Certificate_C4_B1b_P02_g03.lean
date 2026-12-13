-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:12.539648+00:00
-- url     : https://prove2.me/submissions/68e555aa-7165-40aa-8a7e-1f7c747d708b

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_50_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15512419 15512419) (.lf 17287528 18821888)) (.spT (.lf 15441232 15441232) (.lf 17203608 18737968))) (.spC (.lf 26946176 29464129) (.lf 26946176 29464129))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15371007 15371007) (.lf 17136472 18668708)) (.spT (.lf 14609756 15925173) (.lf 17078071 18593621))) (.spC (.lf 26874611 29282147) (.lf 26835244 29282147))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14560073 15865255) (.lf 17019994 18524629)) (.spT (.lf 14503253 15809214) (.lf 20293204 20293204))) (.spC (.lf 26744024 29224175) (.spT (.lf 25420493 25420493) (.lf 26744024 29158882)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14458502 15742805) (.lf 20232614 20232614)) (.spT (.lf 14402243 15621553) (.lf 20172877 20172877))) (.spC (.spT (.lf 25365876 25365876) (.lf 26685684 29106758)) (.spT (.lf 25312096 25312096) (.lf 26646574 29054612)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14287436 15570994) (.lf 20113977 20113977)) (.spT (.lf 14238674 15506542) (.lf 20055897 20055897))) (.spC (.spT (.lf 25259134 25259134) (.lf 26594415 29005331)) (.spT (.lf 25206976 25206976) (.lf 26555496 28940467)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14197013 15460129) (.lf 19998622 19998622)) (.spT (.lf 14141556 15405435) (.lf 19942137 19942137))) (.spC (.spT (.lf 25155606 25155606) (.lf 26497292 28884947)) (.spT (.lf 25105008 25105008) (.lf 26471391 28846094)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14097856 15289470) (.lf 19886426 19886426)) (.spT (.lf 14056634 15240936) (.lf 19831475 19831475))) (.spC (.spT (.lf 25055168 25055168) (.lf 26420040 28784866)) (.spT (.lf 25006071 25006071) (.lf 26381338 28733265)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14005667 15182593) (.lf 14005667 15182593)) (.lf 19777269 19777269)) (.spT (.spC (.lf 13964834 15126526) (.lf 13964834 15126526)) (.lf 19723795 19723795))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_50_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24957703 24957703) (.lf 26342807 28688715)) (.spT (.lf 24910051 24910051) (.lf 26304275 28637339))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_50 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15512419 15512419) (.lf 17287528 18821888)) (.spT (.lf 15441232 15441232) (.lf 17203608 18737968))) (.spC (.lf 26946176 29464129) (.lf 26946176 29464129))) (.spT (.spC (.spT (.lf 15371007 15371007) (.lf 17136472 18668708)) (.spT (.lf 14609756 15925173) (.lf 17078071 18593621))) (.spC (.lf 26874611 29282147) (.lf 26835244 29282147)))) (.spC (.spT (.spC (.spT (.lf 14560073 15865255) (.lf 17019994 18524629)) (.spT (.lf 14503253 15809214) (.lf 20293204 20293204))) (.spC (.lf 26744024 29224175) (.spT (.lf 25420493 25420493) (.lf 26744024 29158882)))) (.spT (.spC (.spT (.lf 14458502 15742805) (.lf 20232614 20232614)) (.spT (.lf 14402243 15621553) (.lf 20172877 20172877))) (.spC (.spT (.lf 25365876 25365876) (.lf 26685684 29106758)) (.spT (.lf 25312096 25312096) (.lf 26646574 29054612)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14287436 15570994) (.lf 20113977 20113977)) (.spT (.lf 14238674 15506542) (.lf 20055897 20055897))) (.spC (.spT (.lf 25259134 25259134) (.lf 26594415 29005331)) (.spT (.lf 25206976 25206976) (.lf 26555496 28940467)))) (.spT (.spC (.spT (.lf 14197013 15460129) (.lf 19998622 19998622)) (.spT (.lf 14141556 15405435) (.lf 19942137 19942137))) (.spC (.spT (.lf 25155606 25155606) (.lf 26497292 28884947)) (.spT (.lf 25105008 25105008) (.lf 26471391 28846094))))) (.spC (.spT (.spC (.spT (.lf 14097856 15289470) (.lf 19886426 19886426)) (.spT (.lf 14056634 15240936) (.lf 19831475 19831475))) (.spC (.spT (.lf 25055168 25055168) (.lf 26420040 28784866)) (.spT (.lf 25006071 25006071) (.lf 26381338 28733265)))) (.spT (.spC (.spT (.spC (.lf 14005667 15182593) (.lf 14005667 15182593)) (.lf 19777269 19777269)) (.spT (.spC (.lf 13964834 15126526) (.lf 13964834 15126526)) (.lf 19723795 19723795))) (.spC (.spT (.lf 24957703 24957703) (.lf 26342807 28688715)) (.spT (.lf 24910051 24910051) (.lf 26304275 28637339))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B1b_sub_50_p0 c4_B1b_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B1b_sub_50_p2 c4_B1b_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B1b_sub_50_p4 c4_B1b_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B1b_sub_50_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_50_p7 c4_B1b_sub_50_p8))))

private theorem c4_B1b_sub_51_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13922808 15077107) (.lf 13854826 15049914)) (.lf 19671039 19671039)) (.spT (.spC (.lf 13828003 15010383) (.lf 13787372 14969753)) (.lf 19618988 19618988))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24863101 24863101) (.lf 26257185 28596869)) (.spT (.lf 24816841 24816841) (.lf 26218722 28545585))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 13767288 14950445) (.spT (.lf 13048562 13048562) (.lf 13747032 14923437))) (.lf 19567630 19567630)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13019623 13019623) (.lf 13710935 14887880)) (.spT (.lf 12990856 12990856) (.lf 13684130 14861074))) (.lf 19516950 19516950)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24771256 24771256) (.lf 26180360 28503634)) (.spT (.lf 24726336 24726336) (.lf 26142047 28452551))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12962261 12962261) (.lf 13664321 14836452)) (.spT (.lf 12933834 12933834) (.lf 13637711 14796536))) (.lf 19466938 19466938)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12905576 12905576) (.lf 13611191 14776206)) (.spT (.lf 12877483 12877483) (.lf 13584671 14743057))) (.lf 19417581 19417581)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24682068 24682068) (.lf 26103534 28404357)) (.spT (.lf 24638440 24638440) (.lf 26065371 28366194))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12849556 12849556) (.lf 13558132 14713995)) (.spT (.lf 12821792 12821792) (.lf 13538301 14687553))) (.lf 19368868 19368868)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12794189 12794189) (.lf 13505306 14655704)) (.spT (.lf 12766748 12766748) (.lf 13485533 14635931))) (.lf 19320787 19320787)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_51_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24595440 24595440) (.lf 26027109 28305531)) (.spT (.lf 24553058 24553058) (.lf 26001766 28280188))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_51 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13922808 15077107) (.lf 13854826 15049914)) (.lf 19671039 19671039)) (.spT (.spC (.lf 13828003 15010383) (.lf 13787372 14969753)) (.lf 19618988 19618988))) (.spC (.spT (.lf 24863101 24863101) (.lf 26257185 28596869)) (.spT (.lf 24816841 24816841) (.lf 26218722 28545585)))) (.spT (.spC (.spT (.spC (.lf 13767288 14950445) (.spT (.lf 13048562 13048562) (.lf 13747032 14923437))) (.lf 19567630 19567630)) (.spT (.spC (.spT (.lf 13019623 13019623) (.lf 13710935 14887880)) (.spT (.lf 12990856 12990856) (.lf 13684130 14861074))) (.lf 19516950 19516950))) (.spC (.spT (.lf 24771256 24771256) (.lf 26180360 28503634)) (.spT (.lf 24726336 24726336) (.lf 26142047 28452551))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12962261 12962261) (.lf 13664321 14836452)) (.spT (.lf 12933834 12933834) (.lf 13637711 14796536))) (.lf 19466938 19466938)) (.spT (.spC (.spT (.lf 12905576 12905576) (.lf 13611191 14776206)) (.spT (.lf 12877483 12877483) (.lf 13584671 14743057))) (.lf 19417581 19417581))) (.spC (.spT (.lf 24682068 24682068) (.lf 26103534 28404357)) (.spT (.lf 24638440 24638440) (.lf 26065371 28366194)))) (.spT (.spC (.spT (.spC (.spT (.lf 12849556 12849556) (.lf 13558132 14713995)) (.spT (.lf 12821792 12821792) (.lf 13538301 14687553))) (.lf 19368868 19368868)) (.spT (.spC (.spT (.lf 12794189 12794189) (.lf 13505306 14655704)) (.spT (.lf 12766748 12766748) (.lf 13485533 14635931))) (.lf 19320787 19320787))) (.spC (.spT (.lf 24595440 24595440) (.lf 26027109 28305531)) (.spT (.lf 24553058 24553058) (.lf 26001766 28280188)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_51_p0 c4_B1b_sub_51_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩) (by decide +kernel) c4_B1b_sub_51_p2 c4_B1b_sub_51_p3) c4_B1b_sub_51_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩) (by decide +kernel) c4_B1b_sub_51_p5 c4_B1b_sub_51_p6) c4_B1b_sub_51_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩) (by decide +kernel) c4_B1b_sub_51_p8 c4_B1b_sub_51_p9) c4_B1b_sub_51_p10)))

private theorem c4_B1b_sub_52_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12739465 12739465) (.lf 13459635 14602175)) (.spT (.lf 12712341 12712341) (.lf 13439928 14575899))) (.lf 19273327 19273327)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12685372 12685372) (.lf 13402232 14544087)) (.spT (.lf 12658559 12658559) (.lf 13382619 14517937))) (.lf 19226477 19226477)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24511282 24511282) (.lf 25957798 28234064)) (.spT (.lf 24470101 24470101) (.lf 25919830 28183440))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12631899 12631899) (.lf 13361041 14493901)) (.spT (.lf 12605392 12605392) (.lf 13335021 14467881))) (.lf 19180226 19180226)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12579036 12579036) (.lf 13309078 14434841)) (.spT (.lf 12552830 12552830) (.lf 13289620 14408897))) (.lf 19134565 19134565)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24429506 24429506) (.lf 25900225 28154196)) (.spT (.lf 24389486 24389486) (.lf 25874932 28103610))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12526772 12526772) (.lf 13257177 14380817)) (.spT (.lf 12500861 12500861) (.lf 13244243 14354950))) (.lf 19089483 19089483)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12475097 12475097) (.lf 13218395 14332814)) (.spT (.lf 12449477 12449477) (.lf 13192603 14300574))) (.lf 19044969 19044969)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24350030 24350030) (.lf 25824407 28064182)) (.spT (.lf 24311130 24311130) (.lf 25786596 28038975))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12424001 12424001) (.lf 13173309 14278786)) (.spT (.lf 12398667 12398667) (.lf 13147592 14253070))) (.lf 19001016 19001016)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12373474 12373474) (.lf 13124696 14218956)) (.spT (.lf 12348421 12348421) (.lf 13099161 14193422))) (.lf 18957612 18957612)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_52_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24272775 24272775) (.lf 25761389 27991715)) (.spT (.lf 24234957 24234957) (.lf 25723727 27954053))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_52 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12739465 12739465) (.lf 13459635 14602175)) (.spT (.lf 12712341 12712341) (.lf 13439928 14575899))) (.lf 19273327 19273327)) (.spT (.spC (.spT (.lf 12685372 12685372) (.lf 13402232 14544087)) (.spT (.lf 12658559 12658559) (.lf 13382619 14517937))) (.lf 19226477 19226477))) (.spC (.spT (.lf 24511282 24511282) (.lf 25957798 28234064)) (.spT (.lf 24470101 24470101) (.lf 25919830 28183440)))) (.spT (.spC (.spT (.spC (.spT (.lf 12631899 12631899) (.lf 13361041 14493901)) (.spT (.lf 12605392 12605392) (.lf 13335021 14467881))) (.lf 19180226 19180226)) (.spT (.spC (.spT (.lf 12579036 12579036) (.lf 13309078 14434841)) (.spT (.lf 12552830 12552830) (.lf 13289620 14408897))) (.lf 19134565 19134565))) (.spC (.spT (.lf 24429506 24429506) (.lf 25900225 28154196)) (.spT (.lf 24389486 24389486) (.lf 25874932 28103610))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12526772 12526772) (.lf 13257177 14380817)) (.spT (.lf 12500861 12500861) (.lf 13244243 14354950))) (.lf 19089483 19089483)) (.spT (.spC (.spT (.lf 12475097 12475097) (.lf 13218395 14332814)) (.spT (.lf 12449477 12449477) (.lf 13192603 14300574))) (.lf 19044969 19044969))) (.spC (.spT (.lf 24350030 24350030) (.lf 25824407 28064182)) (.spT (.lf 24311130 24311130) (.lf 25786596 28038975)))) (.spT (.spC (.spT (.spC (.spT (.lf 12424001 12424001) (.lf 13173309 14278786)) (.spT (.lf 12398667 12398667) (.lf 13147592 14253070))) (.lf 19001016 19001016)) (.spT (.spC (.spT (.lf 12373474 12373474) (.lf 13124696 14218956)) (.spT (.lf 12348421 12348421) (.lf 13099161 14193422))) (.lf 18957612 18957612))) (.spC (.spT (.lf 24272775 24272775) (.lf 25761389 27991715)) (.spT (.lf 24234957 24234957) (.lf 25723727 27954053)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩) (by decide +kernel) c4_B1b_sub_52_p0 c4_B1b_sub_52_p1) c4_B1b_sub_52_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩) (by decide +kernel) c4_B1b_sub_52_p3 c4_B1b_sub_52_p4) c4_B1b_sub_52_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩) (by decide +kernel) c4_B1b_sub_52_p6 c4_B1b_sub_52_p7) c4_B1b_sub_52_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩) (by decide +kernel) c4_B1b_sub_52_p9 c4_B1b_sub_52_p10) c4_B1b_sub_52_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15512419 15512419) (.lf 17287528 18821888)) (.spT (.lf 15441232 15441232) (.lf 17203608 18737968))) (.spC (.lf 26946176 29464129) (.lf 26946176 29464129))) (.spT (.spC (.spT (.lf 15371007 15371007) (.lf 17136472 18668708)) (.spT (.lf 14609756 15925173) (.lf 17078071 18593621))) (.spC (.lf 26874611 29282147) (.lf 26835244 29282147)))) (.spC (.spT (.spC (.spT (.lf 14560073 15865255) (.lf 17019994 18524629)) (.spT (.lf 14503253 15809214) (.lf 20293204 20293204))) (.spC (.lf 26744024 29224175) (.spT (.lf 25420493 25420493) (.lf 26744024 29158882)))) (.spT (.spC (.spT (.lf 14458502 15742805) (.lf 20232614 20232614)) (.spT (.lf 14402243 15621553) (.lf 20172877 20172877))) (.spC (.spT (.lf 25365876 25365876) (.lf 26685684 29106758)) (.spT (.lf 25312096 25312096) (.lf 26646574 29054612)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14287436 15570994) (.lf 20113977 20113977)) (.spT (.lf 14238674 15506542) (.lf 20055897 20055897))) (.spC (.spT (.lf 25259134 25259134) (.lf 26594415 29005331)) (.spT (.lf 25206976 25206976) (.lf 26555496 28940467)))) (.spT (.spC (.spT (.lf 14197013 15460129) (.lf 19998622 19998622)) (.spT (.lf 14141556 15405435) (.lf 19942137 19942137))) (.spC (.spT (.lf 25155606 25155606) (.lf 26497292 28884947)) (.spT (.lf 25105008 25105008) (.lf 26471391 28846094))))) (.spC (.spT (.spC (.spT (.lf 14097856 15289470) (.lf 19886426 19886426)) (.spT (.lf 14056634 15240936) (.lf 19831475 19831475))) (.spC (.spT (.lf 25055168 25055168) (.lf 26420040 28784866)) (.spT (.lf 25006071 25006071) (.lf 26381338 28733265)))) (.spT (.spC (.spT (.spC (.lf 14005667 15182593) (.lf 14005667 15182593)) (.lf 19777269 19777269)) (.spT (.spC (.lf 13964834 15126526) (.lf 13964834 15126526)) (.lf 19723795 19723795))) (.spC (.spT (.lf 24957703 24957703) (.lf 26342807 28688715)) (.spT (.lf 24910051 24910051) (.lf 26304275 28637339))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13922808 15077107) (.lf 13854826 15049914)) (.lf 19671039 19671039)) (.spT (.spC (.lf 13828003 15010383) (.lf 13787372 14969753)) (.lf 19618988 19618988))) (.spC (.spT (.lf 24863101 24863101) (.lf 26257185 28596869)) (.spT (.lf 24816841 24816841) (.lf 26218722 28545585)))) (.spT (.spC (.spT (.spC (.lf 13767288 14950445) (.spT (.lf 13048562 13048562) (.lf 13747032 14923437))) (.lf 19567630 19567630)) (.spT (.spC (.spT (.lf 13019623 13019623) (.lf 13710935 14887880)) (.spT (.lf 12990856 12990856) (.lf 13684130 14861074))) (.lf 19516950 19516950))) (.spC (.spT (.lf 24771256 24771256) (.lf 26180360 28503634)) (.spT (.lf 24726336 24726336) (.lf 26142047 28452551))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12962261 12962261) (.lf 13664321 14836452)) (.spT (.lf 12933834 12933834) (.lf 13637711 14796536))) (.lf 19466938 19466938)) (.spT (.spC (.spT (.lf 12905576 12905576) (.lf 13611191 14776206)) (.spT (.lf 12877483 12877483) (.lf 13584671 14743057))) (.lf 19417581 19417581))) (.spC (.spT (.lf 24682068 24682068) (.lf 26103534 28404357)) (.spT (.lf 24638440 24638440) (.lf 26065371 28366194)))) (.spT (.spC (.spT (.spC (.spT (.lf 12849556 12849556) (.lf 13558132 14713995)) (.spT (.lf 12821792 12821792) (.lf 13538301 14687553))) (.lf 19368868 19368868)) (.spT (.spC (.spT (.lf 12794189 12794189) (.lf 13505306 14655704)) (.spT (.lf 12766748 12766748) (.lf 13485533 14635931))) (.lf 19320787 19320787))) (.spC (.spT (.lf 24595440 24595440) (.lf 26027109 28305531)) (.spT (.lf 24553058 24553058) (.lf 26001766 28280188)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12739465 12739465) (.lf 13459635 14602175)) (.spT (.lf 12712341 12712341) (.lf 13439928 14575899))) (.lf 19273327 19273327)) (.spT (.spC (.spT (.lf 12685372 12685372) (.lf 13402232 14544087)) (.spT (.lf 12658559 12658559) (.lf 13382619 14517937))) (.lf 19226477 19226477))) (.spC (.spT (.lf 24511282 24511282) (.lf 25957798 28234064)) (.spT (.lf 24470101 24470101) (.lf 25919830 28183440)))) (.spT (.spC (.spT (.spC (.spT (.lf 12631899 12631899) (.lf 13361041 14493901)) (.spT (.lf 12605392 12605392) (.lf 13335021 14467881))) (.lf 19180226 19180226)) (.spT (.spC (.spT (.lf 12579036 12579036) (.lf 13309078 14434841)) (.spT (.lf 12552830 12552830) (.lf 13289620 14408897))) (.lf 19134565 19134565))) (.spC (.spT (.lf 24429506 24429506) (.lf 25900225 28154196)) (.spT (.lf 24389486 24389486) (.lf 25874932 28103610))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12526772 12526772) (.lf 13257177 14380817)) (.spT (.lf 12500861 12500861) (.lf 13244243 14354950))) (.lf 19089483 19089483)) (.spT (.spC (.spT (.lf 12475097 12475097) (.lf 13218395 14332814)) (.spT (.lf 12449477 12449477) (.lf 13192603 14300574))) (.lf 19044969 19044969))) (.spC (.spT (.lf 24350030 24350030) (.lf 25824407 28064182)) (.spT (.lf 24311130 24311130) (.lf 25786596 28038975)))) (.spT (.spC (.spT (.spC (.spT (.lf 12424001 12424001) (.lf 13173309 14278786)) (.spT (.lf 12398667 12398667) (.lf 13147592 14253070))) (.lf 19001016 19001016)) (.spT (.spC (.spT (.lf 12373474 12373474) (.lf 13124696 14218956)) (.spT (.lf 12348421 12348421) (.lf 13099161 14193422))) (.lf 18957612 18957612))) (.spC (.spT (.lf 24272775 24272775) (.lf 25761389 27991715)) (.spT (.lf 24234957 24234957) (.lf 25723727 27954053)))))) = true) :=
  ⟨c4_B1b_sub_50, c4_B1b_sub_51, c4_B1b_sub_52⟩
