-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:56.807526+00:00
-- url     : https://prove2.me/submissions/4437609b-3eba-400f-9519-0649de73984f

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_40_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 60086682 102864361) (.lf 60086682 102864361)) (.spC (.lf 60262889 102335739) (.lf 60262889 102335739))) (.spC (.spC (.lf 60439902 101951970) (.lf 60439902 101951970)) (.spC (.lf 60676458 101626706) (.lf 60676458 101626706)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_40_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 60911635 101389501) (.lf 60911635 101389501)) (.spC (.lf 61209637 101210700) (.lf 61209637 101210700))) (.spC (.spC (.lf 61449618 101030963) (.lf 61449618 101030963)) (.spC (.lf 61780315 100940773) (.lf 61780315 100940773)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_40_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53054926 86363523) (.lf 62018543 100899119)) (.spT (.lf 53184644 86297656) (.lf 62170178 100868792))) (.spC (.spT (.lf 53340560 86254969) (.lf 62352436 100868822)) (.spT (.lf 53226754 86188781) (.lf 62504812 100838346)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_40_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53356656 86153028) (.lf 62657358 100838346)) (.spT (.lf 53513204 86140581) (.lf 62841193 100868986))) (.spC (.spT (.lf 53670173 86097363) (.lf 63025524 100868971)) (.spT (.lf 53801332 86061265) (.lf 63179545 100868971)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_40_p4 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53932848 86055971) (.lf 63333986 100899874)) (.spT (.lf 54091163 86043384) (.lf 63519898 100930860))) (.spC (.spT (.lf 54249905 86030694) (.lf 63706311 100961860)) (.spT (.lf 54409074 86018038) (.lf 63893224 100993012)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_40_p5 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54541823 86012457) (.lf 64049113 101023968)) (.spT (.lf 54701848 86031053) (.lf 64237032 101086608))) (.spC (.spT (.lf 54862657 86049679) (.lf 64425872 101149493)) (.spT (.lf 55023623 86036881) (.lf 64614897 101180997)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_40 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 60086682 102864361) (.lf 60086682 102864361)) (.spC (.lf 60262889 102335739) (.lf 60262889 102335739))) (.spC (.spC (.lf 60439902 101951970) (.lf 60439902 101951970)) (.spC (.lf 60676458 101626706) (.lf 60676458 101626706)))) (.spC (.spC (.spC (.lf 60911635 101389501) (.lf 60911635 101389501)) (.spC (.lf 61209637 101210700) (.lf 61209637 101210700))) (.spC (.spC (.lf 61449618 101030963) (.lf 61449618 101030963)) (.spC (.lf 61780315 100940773) (.lf 61780315 100940773))))) (.spC (.spC (.spC (.spC (.spT (.lf 53054926 86363523) (.lf 62018543 100899119)) (.spT (.lf 53184644 86297656) (.lf 62170178 100868792))) (.spC (.spT (.lf 53340560 86254969) (.lf 62352436 100868822)) (.spT (.lf 53226754 86188781) (.lf 62504812 100838346)))) (.spC (.spC (.spT (.lf 53356656 86153028) (.lf 62657358 100838346)) (.spT (.lf 53513204 86140581) (.lf 62841193 100868986))) (.spC (.spT (.lf 53670173 86097363) (.lf 63025524 100868971)) (.spT (.lf 53801332 86061265) (.lf 63179545 100868971))))) (.spC (.spC (.spC (.spT (.lf 53932848 86055971) (.lf 63333986 100899874)) (.spT (.lf 54091163 86043384) (.lf 63519898 100930860))) (.spC (.spT (.lf 54249905 86030694) (.lf 63706311 100961860)) (.spT (.lf 54409074 86018038) (.lf 63893224 100993012)))) (.spC (.spC (.spT (.lf 54541823 86012457) (.lf 64049113 101023968)) (.spT (.lf 54701848 86031053) (.lf 64237032 101086608))) (.spC (.spT (.lf 54862657 86049679) (.lf 64425872 101149493)) (.spT (.lf 55023623 86036881) (.lf 64614897 101180997))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B8_sub_40_p0 c4_B8_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B8_sub_40_p2 c4_B8_sub_40_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B8_sub_40_p4 c4_B8_sub_40_p5)))

private theorem c4_B8_sub_41_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92378286 158897928) (.lf 108480923 186865666)) (.spT (.lf 93102822 158678573) (.lf 109331754 186865666))) (.spC (.spT (.lf 93787066 158524593) (.lf 110135270 186918843)) (.spT (.lf 94569008 158503916) (.lf 111053514 187134900)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_41_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95309819 158493617) (.lf 111923457 187348884)) (.spT (.lf 95523067 158515028) (.lf 112690807 187568126))) (.spC (.spT (.lf 96319483 159047259) (.lf 113630357 187898717)) (.spT (.lf 97027367 159169263) (.lf 114465465 188232760)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_41_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97343722 159325178) (.lf 115370337 188618427)) (.spT (.lf 98561402 159491305) (.lf 116275202 189014306))) (.spC (.spT (.lf 98877234 159715244) (.lf 117187833 189469967)) (.spT (.lf 99603916 159955901) (.lf 118049086 189929302)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_41_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100567980 160604249) (.lf 118916410 190333352)) (.spT (.lf 101307813 160910434) (.lf 119791225 190858241))) (.spC (.spT (.lf 101866090 161145360) (.lf 120730180 191327905)) (.spT (.lf 102564828 161648964) (.lf 121558315 191801125)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_41 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92378286 158897928) (.lf 108480923 186865666)) (.spT (.lf 93102822 158678573) (.lf 109331754 186865666))) (.spC (.spT (.lf 93787066 158524593) (.lf 110135270 186918843)) (.spT (.lf 94569008 158503916) (.lf 111053514 187134900)))) (.spC (.spC (.spT (.lf 95309819 158493617) (.lf 111923457 187348884)) (.spT (.lf 95523067 158515028) (.lf 112690807 187568126))) (.spC (.spT (.lf 96319483 159047259) (.lf 113630357 187898717)) (.spT (.lf 97027367 159169263) (.lf 114465465 188232760))))) (.spC (.spC (.spC (.spT (.lf 97343722 159325178) (.lf 115370337 188618427)) (.spT (.lf 98561402 159491305) (.lf 116275202 189014306))) (.spC (.spT (.lf 98877234 159715244) (.lf 117187833 189469967)) (.spT (.lf 99603916 159955901) (.lf 118049086 189929302)))) (.spC (.spC (.spT (.lf 100567980 160604249) (.lf 118916410 190333352)) (.spT (.lf 101307813 160910434) (.lf 119791225 190858241))) (.spC (.spT (.lf 101866090 161145360) (.lf 120730180 191327905)) (.spT (.lf 102564828 161648964) (.lf 121558315 191801125)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B8_sub_41_p0 c4_B8_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B8_sub_41_p2 c4_B8_sub_41_p3))

private theorem c4_B8_sub_42_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 173401860 299721015) (.lf 205513315 356718849)) (.spT (.lf 176822015 301442177) (.lf 209566832 358745607))) (.spC (.spT (.lf 180310300 302784198) (.lf 213701097 361218091)) (.spT (.lf 183866716 305011897) (.lf 217916108 363747098)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_42_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 186289094 306981317) (.lf 221813991 365900658)) (.spT (.lf 189589491 308557320) (.lf 225743767 368520508))) (.spC (.spT (.lf 193662170 311794362) (.lf 229525535 370968914)) (.spT (.lf 195994172 312492196) (.lf 233369805 373569449)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_42 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 173401860 299721015) (.lf 205513315 356718849)) (.spT (.lf 176822015 301442177) (.lf 209566832 358745607))) (.spC (.spT (.lf 180310300 302784198) (.lf 213701097 361218091)) (.spT (.lf 183866716 305011897) (.lf 217916108 363747098)))) (.spC (.spC (.spT (.lf 186289094 306981317) (.lf 221813991 365900658)) (.spT (.lf 189589491 308557320) (.lf 225743767 368520508))) (.spC (.spT (.lf 193662170 311794362) (.lf 229525535 370968914)) (.spT (.lf 195994172 312492196) (.lf 233369805 373569449))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B8_sub_42_p0 c4_B8_sub_42_p1)

theorem c4_B8_sub_43 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 336056347 588799278) (.lf 398289004 703929693)) (.spT (.lf 349218554 597306483) (.lf 415813720 715878364))) (.spC (.spT (.lf 363142478 605904405) (.lf 432392904 725825874)) (.spT (.lf 375133952 615177273) (.lf 448758373 737884641)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_44 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 657727975 1180187350) (.lf 657727975 1180187350)) (.lf 779529451 1417700230)) (.spT (.lf 711201794 1218411228) (.lf 842905829 1462063695))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_45 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1284654226 2387870791) (.lf 1284654226 2387870791)) (.lf 1693407843 3287128749)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 60086682 102864361) (.lf 60086682 102864361)) (.spC (.lf 60262889 102335739) (.lf 60262889 102335739))) (.spC (.spC (.lf 60439902 101951970) (.lf 60439902 101951970)) (.spC (.lf 60676458 101626706) (.lf 60676458 101626706)))) (.spC (.spC (.spC (.lf 60911635 101389501) (.lf 60911635 101389501)) (.spC (.lf 61209637 101210700) (.lf 61209637 101210700))) (.spC (.spC (.lf 61449618 101030963) (.lf 61449618 101030963)) (.spC (.lf 61780315 100940773) (.lf 61780315 100940773))))) (.spC (.spC (.spC (.spC (.spT (.lf 53054926 86363523) (.lf 62018543 100899119)) (.spT (.lf 53184644 86297656) (.lf 62170178 100868792))) (.spC (.spT (.lf 53340560 86254969) (.lf 62352436 100868822)) (.spT (.lf 53226754 86188781) (.lf 62504812 100838346)))) (.spC (.spC (.spT (.lf 53356656 86153028) (.lf 62657358 100838346)) (.spT (.lf 53513204 86140581) (.lf 62841193 100868986))) (.spC (.spT (.lf 53670173 86097363) (.lf 63025524 100868971)) (.spT (.lf 53801332 86061265) (.lf 63179545 100868971))))) (.spC (.spC (.spC (.spT (.lf 53932848 86055971) (.lf 63333986 100899874)) (.spT (.lf 54091163 86043384) (.lf 63519898 100930860))) (.spC (.spT (.lf 54249905 86030694) (.lf 63706311 100961860)) (.spT (.lf 54409074 86018038) (.lf 63893224 100993012)))) (.spC (.spC (.spT (.lf 54541823 86012457) (.lf 64049113 101023968)) (.spT (.lf 54701848 86031053) (.lf 64237032 101086608))) (.spC (.spT (.lf 54862657 86049679) (.lf 64425872 101149493)) (.spT (.lf 55023623 86036881) (.lf 64614897 101180997))))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92378286 158897928) (.lf 108480923 186865666)) (.spT (.lf 93102822 158678573) (.lf 109331754 186865666))) (.spC (.spT (.lf 93787066 158524593) (.lf 110135270 186918843)) (.spT (.lf 94569008 158503916) (.lf 111053514 187134900)))) (.spC (.spC (.spT (.lf 95309819 158493617) (.lf 111923457 187348884)) (.spT (.lf 95523067 158515028) (.lf 112690807 187568126))) (.spC (.spT (.lf 96319483 159047259) (.lf 113630357 187898717)) (.spT (.lf 97027367 159169263) (.lf 114465465 188232760))))) (.spC (.spC (.spC (.spT (.lf 97343722 159325178) (.lf 115370337 188618427)) (.spT (.lf 98561402 159491305) (.lf 116275202 189014306))) (.spC (.spT (.lf 98877234 159715244) (.lf 117187833 189469967)) (.spT (.lf 99603916 159955901) (.lf 118049086 189929302)))) (.spC (.spC (.spT (.lf 100567980 160604249) (.lf 118916410 190333352)) (.spT (.lf 101307813 160910434) (.lf 119791225 190858241))) (.spC (.spT (.lf 101866090 161145360) (.lf 120730180 191327905)) (.spT (.lf 102564828 161648964) (.lf 121558315 191801125)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 173401860 299721015) (.lf 205513315 356718849)) (.spT (.lf 176822015 301442177) (.lf 209566832 358745607))) (.spC (.spT (.lf 180310300 302784198) (.lf 213701097 361218091)) (.spT (.lf 183866716 305011897) (.lf 217916108 363747098)))) (.spC (.spC (.spT (.lf 186289094 306981317) (.lf 221813991 365900658)) (.spT (.lf 189589491 308557320) (.lf 225743767 368520508))) (.spC (.spT (.lf 193662170 311794362) (.lf 229525535 370968914)) (.spT (.lf 195994172 312492196) (.lf 233369805 373569449))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 336056347 588799278) (.lf 398289004 703929693)) (.spT (.lf 349218554 597306483) (.lf 415813720 715878364))) (.spC (.spT (.lf 363142478 605904405) (.lf 432392904 725825874)) (.spT (.lf 375133952 615177273) (.lf 448758373 737884641)))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 657727975 1180187350) (.lf 657727975 1180187350)) (.lf 779529451 1417700230)) (.spT (.lf 711201794 1218411228) (.lf 842905829 1462063695))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1284654226 2387870791) (.lf 1284654226 2387870791)) (.lf 1693407843 3287128749)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B8_sub_40, c4_B8_sub_41, c4_B8_sub_42, c4_B8_sub_43, c4_B8_sub_44, c4_B8_sub_45, c4_B8_bot_s1_0⟩
