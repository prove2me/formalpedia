-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:22:31.958362+00:00
-- url     : https://prove2.me/submissions/05f3008d-1c92-4be3-9599-85bd03272406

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

private theorem c4_B0b_sub_116_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101466765 101466765) (.lf 121753531 121753531)) (.spT (.lf 101066884 101066884) (.lf 121298693 121298693))) (.spC (.spT (.lf 142040296 142040296) (.lf 149923727 154494806)) (.spT (.lf 141530502 141530502) (.lf 149340933 153912012)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100691860 100691860) (.lf 120872950 120872950)) (.spT (.lf 100340286 100340286) (.lf 120474654 120474654))) (.spC (.spT (.lf 141054040 141054040) (.lf 148900768 153312129)) (.spT (.lf 140609022 140609022) (.lf 148465385 152804183)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100010862 100010862) (.lf 120102283 120102283)) (.spT (.lf 99702385 99702385) (.lf 119754429 119754429))) (.spC (.spT (.lf 140193704 140193704) (.lf 148031819 152365625)) (.spT (.lf 139806473 139806473) (.lf 147599189 152005100)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99413739 99413739) (.lf 119429786 119429786)) (.spT (.lf 99143890 99143890) (.lf 119127142 119127142))) (.spC (.spT (.lf 139445833 139445833) (.lf 147238663 151639568)) (.spT (.lf 139110395 139110395) (.lf 146880244 151281148)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98891875 98891875) (.lf 118845372 118845372)) (.spT (.lf 98656799 98656799) (.lf 118583427 118583427))) (.spC (.spT (.lf 138798869 138798869) (.lf 146525835 150985664)) (.spT (.lf 138510055 138510055) (.lf 146240349 150700178)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98437828 98437828) (.lf 118340331 118340331)) (.spT (.lf 98234183 98234183) (.lf 118115174 118115174))) (.spC (.spT (.lf 138242834 138242834) (.lf 145954236 150410345)) (.spT (.lf 137996164 137996164) (.lf 145670002 150197170)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98045139 98045139) (.lf 117907104 117907104)) (.spT (.lf 97870016 97870016) (.lf 117715329 117715329))) (.spC (.spT (.lf 137769070 137769070) (.lf 145457274 149972052)) (.spT (.lf 137560641 137560641) (.lf 145174008 149688786)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_116_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 97708177 97708177) (.lf 117539102 117539102)) (.spT (.lf 97559027 97559027) (.lf 117377728 117377728))) (.spC (.spT (.lf 137370027 137370027) (.lf 144890534 149464215)) (.spT (.lf 137196428 137196428) (.lf 144749315 149322996)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_116 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101466765 101466765) (.lf 121753531 121753531)) (.spT (.lf 101066884 101066884) (.lf 121298693 121298693))) (.spC (.spT (.lf 142040296 142040296) (.lf 149923727 154494806)) (.spT (.lf 141530502 141530502) (.lf 149340933 153912012)))) (.spT (.spC (.spT (.lf 100691860 100691860) (.lf 120872950 120872950)) (.spT (.lf 100340286 100340286) (.lf 120474654 120474654))) (.spC (.spT (.lf 141054040 141054040) (.lf 148900768 153312129)) (.spT (.lf 140609022 140609022) (.lf 148465385 152804183))))) (.spC (.spT (.spC (.spT (.lf 100010862 100010862) (.lf 120102283 120102283)) (.spT (.lf 99702385 99702385) (.lf 119754429 119754429))) (.spC (.spT (.lf 140193704 140193704) (.lf 148031819 152365625)) (.spT (.lf 139806473 139806473) (.lf 147599189 152005100)))) (.spT (.spC (.spT (.lf 99413739 99413739) (.lf 119429786 119429786)) (.spT (.lf 99143890 99143890) (.lf 119127142 119127142))) (.spC (.spT (.lf 139445833 139445833) (.lf 147238663 151639568)) (.spT (.lf 139110395 139110395) (.lf 146880244 151281148)))))) (.spC (.spC (.spT (.spC (.spT (.lf 98891875 98891875) (.lf 118845372 118845372)) (.spT (.lf 98656799 98656799) (.lf 118583427 118583427))) (.spC (.spT (.lf 138798869 138798869) (.lf 146525835 150985664)) (.spT (.lf 138510055 138510055) (.lf 146240349 150700178)))) (.spT (.spC (.spT (.lf 98437828 98437828) (.lf 118340331 118340331)) (.spT (.lf 98234183 98234183) (.lf 118115174 118115174))) (.spC (.spT (.lf 138242834 138242834) (.lf 145954236 150410345)) (.spT (.lf 137996164 137996164) (.lf 145670002 150197170))))) (.spC (.spT (.spC (.spT (.lf 98045139 98045139) (.lf 117907104 117907104)) (.spT (.lf 97870016 97870016) (.lf 117715329 117715329))) (.spC (.spT (.lf 137769070 137769070) (.lf 145457274 149972052)) (.spT (.lf 137560641 137560641) (.lf 145174008 149688786)))) (.spT (.spC (.spT (.lf 97708177 97708177) (.lf 117539102 117539102)) (.spT (.lf 97559027 97559027) (.lf 117377728 117377728))) (.spC (.spT (.lf 137370027 137370027) (.lf 144890534 149464215)) (.spT (.lf 137196428 137196428) (.lf 144749315 149322996))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B0b_sub_116_p0 c4_B0b_sub_116_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B0b_sub_116_p2 c4_B0b_sub_116_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B0b_sub_116_p4 c4_B0b_sub_116_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B0b_sub_116_p6 c4_B0b_sub_116_p7)))

private theorem c4_B0b_sub_117_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩
      (.spC (.spT (.spC (.lf 206631905 216066297) (.lf 206631905 216066297)) (.lf 255215214 255215214)) (.spT (.lf 203253383 212278205) (.lf 250885617 250885617))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 299135212 299135212) (.lf 311064096 331154063)) (.spT (.lf 294129928 294129928) (.lf 306250725 325137349))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200077177 208777062) (.lf 247138467 247138467)) (.spT (.lf 201723718 201723718) (.lf 243885462 243885462))) (.spC (.spT (.lf 289801472 289801472) (.lf 301662927 320151963)) (.spT (.lf 286047206 286047206) (.lf 298141570 315750267)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199326436 199326436) (.lf 241055410 241055410)) (.spT (.lf 197234998 197234998) (.lf 238590279 238590279))) (.spC (.spT (.lf 282784384 282784384) (.lf 295280248 312177192)) (.spT (.lf 279945560 279945560) (.lf 292407872 308730341)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195409376 195409376) (.lf 236442292 236442292)) (.spT (.lf 193816315 193816315) (.lf 234571761 234571761))) (.spC (.spT (.lf 277475209 277475209) (.lf 289998854 305760092)) (.spT (.lf 275327207 275327207) (.lf 287882074 303078837)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 192427964 192427964) (.lf 232945447 232945447)) (.spT (.lf 191220821 191220821) (.lf 231535307 231535307))) (.spC (.spT (.lf 273462931 273462931) (.lf 286089714 300823401)) (.spT (.lf 271849794 271849794) (.lf 284696872 299012707)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190174921 190174921) (.lf 230317518 230317518)) (.spT (.lf 189273196 189273196) (.lf 229271716 229271716))) (.spC (.spT (.lf 270460116 270460116) (.lf 283588008 297405321)) (.spT (.lf 269270236 269270236) (.lf 282346621 295888070)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 188500972 188500972) (.lf 228380394 228380394)) (.spT (.lf 187845563 187845563) (.lf 227628419 227628419))) (.spC (.spT (.lf 268259816 268259816) (.lf 281388838 294751005)) (.spT (.lf 267411276 267411276) (.lf 280703193 293653973)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_117_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 187295951 187295951) (.lf 227002649 227002649)) (.spT (.lf 186842520 186842520) (.lf 226491617 226491617))) (.spC (.spT (.lf 266709348 266709348) (.lf 280005632 292664546)) (.spT (.lf 266140714 266140714) (.lf 279322024 292117660)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_117 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 206631905 216066297) (.lf 206631905 216066297)) (.lf 255215214 255215214)) (.spT (.lf 203253383 212278205) (.lf 250885617 250885617))) (.spC (.spT (.lf 299135212 299135212) (.lf 311064096 331154063)) (.spT (.lf 294129928 294129928) (.lf 306250725 325137349)))) (.spT (.spC (.spT (.lf 200077177 208777062) (.lf 247138467 247138467)) (.spT (.lf 201723718 201723718) (.lf 243885462 243885462))) (.spC (.spT (.lf 289801472 289801472) (.lf 301662927 320151963)) (.spT (.lf 286047206 286047206) (.lf 298141570 315750267))))) (.spC (.spT (.spC (.spT (.lf 199326436 199326436) (.lf 241055410 241055410)) (.spT (.lf 197234998 197234998) (.lf 238590279 238590279))) (.spC (.spT (.lf 282784384 282784384) (.lf 295280248 312177192)) (.spT (.lf 279945560 279945560) (.lf 292407872 308730341)))) (.spT (.spC (.spT (.lf 195409376 195409376) (.lf 236442292 236442292)) (.spT (.lf 193816315 193816315) (.lf 234571761 234571761))) (.spC (.spT (.lf 277475209 277475209) (.lf 289998854 305760092)) (.spT (.lf 275327207 275327207) (.lf 287882074 303078837)))))) (.spC (.spC (.spT (.spC (.spT (.lf 192427964 192427964) (.lf 232945447 232945447)) (.spT (.lf 191220821 191220821) (.lf 231535307 231535307))) (.spC (.spT (.lf 273462931 273462931) (.lf 286089714 300823401)) (.spT (.lf 271849794 271849794) (.lf 284696872 299012707)))) (.spT (.spC (.spT (.lf 190174921 190174921) (.lf 230317518 230317518)) (.spT (.lf 189273196 189273196) (.lf 229271716 229271716))) (.spC (.spT (.lf 270460116 270460116) (.lf 283588008 297405321)) (.spT (.lf 269270236 269270236) (.lf 282346621 295888070))))) (.spC (.spT (.spC (.spT (.lf 188500972 188500972) (.lf 228380394 228380394)) (.spT (.lf 187845563 187845563) (.lf 227628419 227628419))) (.spC (.spT (.lf 268259816 268259816) (.lf 281388838 294751005)) (.spT (.lf 267411276 267411276) (.lf 280703193 293653973)))) (.spT (.spC (.spT (.lf 187295951 187295951) (.lf 227002649 227002649)) (.spT (.lf 186842520 186842520) (.lf 226491617 226491617))) (.spC (.spT (.lf 266709348 266709348) (.lf 280005632 292664546)) (.spT (.lf 266140714 266140714) (.lf 279322024 292117660))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0b_sub_117_p0 c4_B0b_sub_117_p1) c4_B0b_sub_117_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B0b_sub_117_p3 c4_B0b_sub_117_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B0b_sub_117_p5 c4_B0b_sub_117_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B0b_sub_117_p7 c4_B0b_sub_117_p8)))

private theorem c4_B0b_sub_118_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 389810415 420849698) (.lf 389810415 420849698)) (.spC (.lf 470040791 514941867) (.lf 470040791 514941867))) (.spT (.spC (.lf 379704021 408023878) (.lf 379704021 408023878)) (.lf 458587633 499169192))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_118_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 548314196 610639539) (.lf 587315624 658817773)) (.spT (.lf 535611937 590213172) (.lf 573709857 637275308))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_118_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 371995606 398312585) (.lf 371995606 398312585)) (.lf 448960214 486501199)) (.spT (.spC (.lf 366588693 390600743) (.lf 366588693 390600743)) (.lf 442434630 477507545))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_118_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 525152801 577477975) (.lf 562506766 621423816)) (.spT (.lf 518028635 566082716) (.lf 554875860 609432393))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_118_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 362517255 384719855) (.lf 362517255 384719855)) (.lf 437520824 470661445)) (.spT (.spC (.lf 359340375 380807333) (.lf 359340375 380807333)) (.lf 433686660 465221343))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_118_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 512270361 556733518) (.lf 548708002 600673026)) (.spT (.lf 507717741 551158200) (.lf 544971663 593734111))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_118_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357248844 377509997) (.lf 431162398 461432678)) (.spT (.lf 355851976 375360507) (.lf 430243445 458955044))) (.spC (.spT (.lf 505813521 545779559) (.lf 541791889 589165238)) (.spT (.lf 503279441 542737013) (.lf 540207702 584940740)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_118 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 389810415 420849698) (.lf 389810415 420849698)) (.spC (.lf 470040791 514941867) (.lf 470040791 514941867))) (.spT (.spC (.lf 379704021 408023878) (.lf 379704021 408023878)) (.lf 458587633 499169192))) (.spC (.spT (.lf 548314196 610639539) (.lf 587315624 658817773)) (.spT (.lf 535611937 590213172) (.lf 573709857 637275308)))) (.spT (.spC (.spT (.spC (.lf 371995606 398312585) (.lf 371995606 398312585)) (.lf 448960214 486501199)) (.spT (.spC (.lf 366588693 390600743) (.lf 366588693 390600743)) (.lf 442434630 477507545))) (.spC (.spT (.lf 525152801 577477975) (.lf 562506766 621423816)) (.spT (.lf 518028635 566082716) (.lf 554875860 609432393))))) (.spC (.spT (.spC (.spT (.spC (.lf 362517255 384719855) (.lf 362517255 384719855)) (.lf 437520824 470661445)) (.spT (.spC (.lf 359340375 380807333) (.lf 359340375 380807333)) (.lf 433686660 465221343))) (.spC (.spT (.lf 512270361 556733518) (.lf 548708002 600673026)) (.spT (.lf 507717741 551158200) (.lf 544971663 593734111)))) (.spT (.spC (.spT (.lf 357248844 377509997) (.lf 431162398 461432678)) (.spT (.lf 355851976 375360507) (.lf 430243445 458955044))) (.spC (.spT (.lf 505813521 545779559) (.lf 541791889 589165238)) (.spT (.lf 503279441 542737013) (.lf 540207702 584940740)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0b_sub_118_p0 c4_B0b_sub_118_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0b_sub_118_p2 c4_B0b_sub_118_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0b_sub_118_p4 c4_B0b_sub_118_p5) c4_B0b_sub_118_p6))

private theorem c4_B0b_sub_119_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 733110811 838791694) (.lf 723087812 825904981)) (.spC (.lf 879418334 1035441590) (.lf 879418334 1035441590))) (.spT (.spC (.lf 704889299 796009083) (.lf 704889299 796009083)) (.spC (.lf 847690149 982865514) (.lf 847690149 982865514)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_119_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 1021767339 1237988425) (.lf 1021767339 1237988425)) (.spC (.lf 1158287401 1442768518) (.lf 1158287401 1442768518))) (.spT (.lf 986533982 1170349534) (.lf 1120406026 1361889535))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_119_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 690629518 771733056) (.lf 690629518 771733056)) (.spC (.lf 832029958 950344138) (.lf 832029958 950344138))) (.spT (.spC (.lf 683911332 759240705) (.lf 683911332 759240705)) (.lf 823936282 931692485))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_119_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 967819518 1130083797) (.lf 1103193020 1315969800)) (.spT (.lf 959235335 1109619858) (.lf 1093688823 1288222253))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_119 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 733110811 838791694) (.lf 723087812 825904981)) (.spC (.lf 879418334 1035441590) (.lf 879418334 1035441590))) (.spT (.spC (.lf 704889299 796009083) (.lf 704889299 796009083)) (.spC (.lf 847690149 982865514) (.lf 847690149 982865514)))) (.spC (.spT (.spC (.lf 1021767339 1237988425) (.lf 1021767339 1237988425)) (.spC (.lf 1158287401 1442768518) (.lf 1158287401 1442768518))) (.spT (.lf 986533982 1170349534) (.lf 1120406026 1361889535)))) (.spT (.spC (.spT (.spC (.lf 690629518 771733056) (.lf 690629518 771733056)) (.spC (.lf 832029958 950344138) (.lf 832029958 950344138))) (.spT (.spC (.lf 683911332 759240705) (.lf 683911332 759240705)) (.lf 823936282 931692485))) (.spC (.spT (.lf 967819518 1130083797) (.lf 1103193020 1315969800)) (.spT (.lf 959235335 1109619858) (.lf 1093688823 1288222253))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_119_p0 c4_B0b_sub_119_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_119_p2 c4_B0b_sub_119_p3))

private theorem c4_B0b_sub_120_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1291091254 1655357617) (.lf 1420729515 1872303279)) (.spT (.lf 1251365369 1559543342) (.lf 1312907928 1656985727))) (.spC (.spT (.lf 1543833680 2089787034) (.lf 1663072867 2315713914)) (.spT (.lf 1499385494 1960369333) (.lf 1560336123 2063985404)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_120_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1227210306 1498897056) (.lf 1292863533 1594851771)) (.spT (.lf 1223902198 1469486212) (.lf 1284094109 1559774079))) (.spC (.lf 1524059363 1950575553) (.lf 1524059363 1950575553))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_120_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩
      (.spC (.spT (.lf 1784680561 2551292588) (.lf 1896223097 2792368390)) (.lf 1785783442 2479453736)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_120_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 2033201326 3127828107) (.lf 2009650731 3041475927)) (.spC (.lf 2145589339 3403452904) (.lf 2120736952 3304043360))) (.spT (.lf 1950010083 2807618344) (.lf 2055733521 3034727952))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_120_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1755426390 2332359725) (.lf 1755426390 2332359725)) (.spC (.lf 1974342538 2775626513) (.lf 1966660271 2725691779))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_120 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1291091254 1655357617) (.lf 1420729515 1872303279)) (.spT (.lf 1251365369 1559543342) (.lf 1312907928 1656985727))) (.spC (.spT (.lf 1543833680 2089787034) (.lf 1663072867 2315713914)) (.spT (.lf 1499385494 1960369333) (.lf 1560336123 2063985404)))) (.spT (.spC (.spT (.lf 1227210306 1498897056) (.lf 1292863533 1594851771)) (.spT (.lf 1223902198 1469486212) (.lf 1284094109 1559774079))) (.spC (.lf 1524059363 1950575553) (.lf 1524059363 1950575553)))) (.spC (.spT (.spC (.spT (.lf 1784680561 2551292588) (.lf 1896223097 2792368390)) (.lf 1785783442 2479453736)) (.spC (.spT (.spC (.lf 2033201326 3127828107) (.lf 2009650731 3041475927)) (.spC (.lf 2145589339 3403452904) (.lf 2120736952 3304043360))) (.spT (.lf 1950010083 2807618344) (.lf 2055733521 3034727952)))) (.spT (.spC (.lf 1755426390 2332359725) (.lf 1755426390 2332359725)) (.spC (.lf 1974342538 2775626513) (.lf 1966660271 2725691779))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B0b_sub_120_p0 c4_B0b_sub_120_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩) (by decide +kernel) c4_B0b_sub_120_p2 c4_B0b_sub_120_p3) c4_B0b_sub_120_p4))

theorem c4_B0b_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101466765 101466765) (.lf 121753531 121753531)) (.spT (.lf 101066884 101066884) (.lf 121298693 121298693))) (.spC (.spT (.lf 142040296 142040296) (.lf 149923727 154494806)) (.spT (.lf 141530502 141530502) (.lf 149340933 153912012)))) (.spT (.spC (.spT (.lf 100691860 100691860) (.lf 120872950 120872950)) (.spT (.lf 100340286 100340286) (.lf 120474654 120474654))) (.spC (.spT (.lf 141054040 141054040) (.lf 148900768 153312129)) (.spT (.lf 140609022 140609022) (.lf 148465385 152804183))))) (.spC (.spT (.spC (.spT (.lf 100010862 100010862) (.lf 120102283 120102283)) (.spT (.lf 99702385 99702385) (.lf 119754429 119754429))) (.spC (.spT (.lf 140193704 140193704) (.lf 148031819 152365625)) (.spT (.lf 139806473 139806473) (.lf 147599189 152005100)))) (.spT (.spC (.spT (.lf 99413739 99413739) (.lf 119429786 119429786)) (.spT (.lf 99143890 99143890) (.lf 119127142 119127142))) (.spC (.spT (.lf 139445833 139445833) (.lf 147238663 151639568)) (.spT (.lf 139110395 139110395) (.lf 146880244 151281148)))))) (.spC (.spC (.spT (.spC (.spT (.lf 98891875 98891875) (.lf 118845372 118845372)) (.spT (.lf 98656799 98656799) (.lf 118583427 118583427))) (.spC (.spT (.lf 138798869 138798869) (.lf 146525835 150985664)) (.spT (.lf 138510055 138510055) (.lf 146240349 150700178)))) (.spT (.spC (.spT (.lf 98437828 98437828) (.lf 118340331 118340331)) (.spT (.lf 98234183 98234183) (.lf 118115174 118115174))) (.spC (.spT (.lf 138242834 138242834) (.lf 145954236 150410345)) (.spT (.lf 137996164 137996164) (.lf 145670002 150197170))))) (.spC (.spT (.spC (.spT (.lf 98045139 98045139) (.lf 117907104 117907104)) (.spT (.lf 97870016 97870016) (.lf 117715329 117715329))) (.spC (.spT (.lf 137769070 137769070) (.lf 145457274 149972052)) (.spT (.lf 137560641 137560641) (.lf 145174008 149688786)))) (.spT (.spC (.spT (.lf 97708177 97708177) (.lf 117539102 117539102)) (.spT (.lf 97559027 97559027) (.lf 117377728 117377728))) (.spC (.spT (.lf 137370027 137370027) (.lf 144890534 149464215)) (.spT (.lf 137196428 137196428) (.lf 144749315 149322996))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 206631905 216066297) (.lf 206631905 216066297)) (.lf 255215214 255215214)) (.spT (.lf 203253383 212278205) (.lf 250885617 250885617))) (.spC (.spT (.lf 299135212 299135212) (.lf 311064096 331154063)) (.spT (.lf 294129928 294129928) (.lf 306250725 325137349)))) (.spT (.spC (.spT (.lf 200077177 208777062) (.lf 247138467 247138467)) (.spT (.lf 201723718 201723718) (.lf 243885462 243885462))) (.spC (.spT (.lf 289801472 289801472) (.lf 301662927 320151963)) (.spT (.lf 286047206 286047206) (.lf 298141570 315750267))))) (.spC (.spT (.spC (.spT (.lf 199326436 199326436) (.lf 241055410 241055410)) (.spT (.lf 197234998 197234998) (.lf 238590279 238590279))) (.spC (.spT (.lf 282784384 282784384) (.lf 295280248 312177192)) (.spT (.lf 279945560 279945560) (.lf 292407872 308730341)))) (.spT (.spC (.spT (.lf 195409376 195409376) (.lf 236442292 236442292)) (.spT (.lf 193816315 193816315) (.lf 234571761 234571761))) (.spC (.spT (.lf 277475209 277475209) (.lf 289998854 305760092)) (.spT (.lf 275327207 275327207) (.lf 287882074 303078837)))))) (.spC (.spC (.spT (.spC (.spT (.lf 192427964 192427964) (.lf 232945447 232945447)) (.spT (.lf 191220821 191220821) (.lf 231535307 231535307))) (.spC (.spT (.lf 273462931 273462931) (.lf 286089714 300823401)) (.spT (.lf 271849794 271849794) (.lf 284696872 299012707)))) (.spT (.spC (.spT (.lf 190174921 190174921) (.lf 230317518 230317518)) (.spT (.lf 189273196 189273196) (.lf 229271716 229271716))) (.spC (.spT (.lf 270460116 270460116) (.lf 283588008 297405321)) (.spT (.lf 269270236 269270236) (.lf 282346621 295888070))))) (.spC (.spT (.spC (.spT (.lf 188500972 188500972) (.lf 228380394 228380394)) (.spT (.lf 187845563 187845563) (.lf 227628419 227628419))) (.spC (.spT (.lf 268259816 268259816) (.lf 281388838 294751005)) (.spT (.lf 267411276 267411276) (.lf 280703193 293653973)))) (.spT (.spC (.spT (.lf 187295951 187295951) (.lf 227002649 227002649)) (.spT (.lf 186842520 186842520) (.lf 226491617 226491617))) (.spC (.spT (.lf 266709348 266709348) (.lf 280005632 292664546)) (.spT (.lf 266140714 266140714) (.lf 279322024 292117660))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 389810415 420849698) (.lf 389810415 420849698)) (.spC (.lf 470040791 514941867) (.lf 470040791 514941867))) (.spT (.spC (.lf 379704021 408023878) (.lf 379704021 408023878)) (.lf 458587633 499169192))) (.spC (.spT (.lf 548314196 610639539) (.lf 587315624 658817773)) (.spT (.lf 535611937 590213172) (.lf 573709857 637275308)))) (.spT (.spC (.spT (.spC (.lf 371995606 398312585) (.lf 371995606 398312585)) (.lf 448960214 486501199)) (.spT (.spC (.lf 366588693 390600743) (.lf 366588693 390600743)) (.lf 442434630 477507545))) (.spC (.spT (.lf 525152801 577477975) (.lf 562506766 621423816)) (.spT (.lf 518028635 566082716) (.lf 554875860 609432393))))) (.spC (.spT (.spC (.spT (.spC (.lf 362517255 384719855) (.lf 362517255 384719855)) (.lf 437520824 470661445)) (.spT (.spC (.lf 359340375 380807333) (.lf 359340375 380807333)) (.lf 433686660 465221343))) (.spC (.spT (.lf 512270361 556733518) (.lf 548708002 600673026)) (.spT (.lf 507717741 551158200) (.lf 544971663 593734111)))) (.spT (.spC (.spT (.lf 357248844 377509997) (.lf 431162398 461432678)) (.spT (.lf 355851976 375360507) (.lf 430243445 458955044))) (.spC (.spT (.lf 505813521 545779559) (.lf 541791889 589165238)) (.spT (.lf 503279441 542737013) (.lf 540207702 584940740)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 733110811 838791694) (.lf 723087812 825904981)) (.spC (.lf 879418334 1035441590) (.lf 879418334 1035441590))) (.spT (.spC (.lf 704889299 796009083) (.lf 704889299 796009083)) (.spC (.lf 847690149 982865514) (.lf 847690149 982865514)))) (.spC (.spT (.spC (.lf 1021767339 1237988425) (.lf 1021767339 1237988425)) (.spC (.lf 1158287401 1442768518) (.lf 1158287401 1442768518))) (.spT (.lf 986533982 1170349534) (.lf 1120406026 1361889535)))) (.spT (.spC (.spT (.spC (.lf 690629518 771733056) (.lf 690629518 771733056)) (.spC (.lf 832029958 950344138) (.lf 832029958 950344138))) (.spT (.spC (.lf 683911332 759240705) (.lf 683911332 759240705)) (.lf 823936282 931692485))) (.spC (.spT (.lf 967819518 1130083797) (.lf 1103193020 1315969800)) (.spT (.lf 959235335 1109619858) (.lf 1093688823 1288222253))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1291091254 1655357617) (.lf 1420729515 1872303279)) (.spT (.lf 1251365369 1559543342) (.lf 1312907928 1656985727))) (.spC (.spT (.lf 1543833680 2089787034) (.lf 1663072867 2315713914)) (.spT (.lf 1499385494 1960369333) (.lf 1560336123 2063985404)))) (.spT (.spC (.spT (.lf 1227210306 1498897056) (.lf 1292863533 1594851771)) (.spT (.lf 1223902198 1469486212) (.lf 1284094109 1559774079))) (.spC (.lf 1524059363 1950575553) (.lf 1524059363 1950575553)))) (.spC (.spT (.spC (.spT (.lf 1784680561 2551292588) (.lf 1896223097 2792368390)) (.lf 1785783442 2479453736)) (.spC (.spT (.spC (.lf 2033201326 3127828107) (.lf 2009650731 3041475927)) (.spC (.lf 2145589339 3403452904) (.lf 2120736952 3304043360))) (.spT (.lf 1950010083 2807618344) (.lf 2055733521 3034727952)))) (.spT (.spC (.lf 1755426390 2332359725) (.lf 1755426390 2332359725)) (.spC (.lf 1974342538 2775626513) (.lf 1966660271 2725691779))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0b_sub_116, c4_B0b_sub_117, c4_B0b_sub_118, c4_B0b_sub_119, c4_B0b_sub_120, c4_B0b_bot_s1_1⟩
