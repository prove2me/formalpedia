-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P10_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:59.13853+00:00
-- url     : https://prove2.me/submissions/bf3cd079-0f00-4faa-a3d3-586ae718d1c2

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_154_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55954078 55954078) (.lf 65895118 65895118)) (.spT (.lf 55938601 55938601) (.lf 65885185 65885185))) (.spC (.spT (.lf 75836157 75836157) (.lf 80214323 81373251)) (.spT (.lf 75831769 75831769) (.lf 80214323 81373251)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55924051 55924051) (.lf 65876286 65876286)) (.spT (.lf 55910416 55910416) (.lf 65868404 65868404))) (.spC (.spT (.lf 75828520 75828520) (.lf 80214323 81334046)) (.spT (.lf 75826393 75826393) (.lf 80214323 81334046)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55897681 55897681) (.lf 65861527 65861527)) (.spT (.lf 55885834 55885834) (.lf 65855638 65855638))) (.spC (.spT (.lf 75825372 75825372) (.lf 80253529 81373251)) (.spT (.lf 75825443 75825443) (.lf 80253529 81373251)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55874863 55874863) (.lf 65850726 65850726)) (.spT (.lf 55864755 55864755) (.lf 65846775 65846775))) (.spC (.spT (.lf 75826588 75826588) (.lf 80253529 81373251)) (.spT (.lf 75828795 75828795) (.lf 80253529 81373251)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55855498 55855498) (.lf 65843773 65843773)) (.spT (.lf 55847080 55847080) (.lf 65841707 65841707))) (.spC (.spT (.lf 75832048 75832048) (.lf 80253529 81358750)) (.spT (.lf 75836333 75836333) (.lf 80253529 81358750)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55839491 55839491) (.lf 65840564 65840564)) (.spT (.lf 55832718 55832718) (.lf 65840331 65840331))) (.spC (.spT (.lf 75841636 75841636) (.lf 80292734 81397956)) (.spT (.lf 75847945 75847945) (.lf 80292734 81397956)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55826751 55826751) (.lf 65840998 65840998)) (.spT (.lf 55821580 55821580) (.lf 65842551 65842551))) (.spC (.spT (.lf 75855244 75855244) (.lf 80292715 81397937)) (.spT (.lf 75863523 75863523) (.lf 80331920 81397937)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_154_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 55817192 55817192) (.lf 65844980 65844980)) (.spT (.lf 55813579 55813579) (.lf 65848272 65848272))) (.spC (.spT (.lf 75872767 75872767) (.lf 80331939 81398052)) (.spT (.lf 75882965 75882965) (.lf 80371164 81437276)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_154 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55954078 55954078) (.lf 65895118 65895118)) (.spT (.lf 55938601 55938601) (.lf 65885185 65885185))) (.spC (.spT (.lf 75836157 75836157) (.lf 80214323 81373251)) (.spT (.lf 75831769 75831769) (.lf 80214323 81373251)))) (.spT (.spC (.spT (.lf 55924051 55924051) (.lf 65876286 65876286)) (.spT (.lf 55910416 55910416) (.lf 65868404 65868404))) (.spC (.spT (.lf 75828520 75828520) (.lf 80214323 81334046)) (.spT (.lf 75826393 75826393) (.lf 80214323 81334046))))) (.spC (.spT (.spC (.spT (.lf 55897681 55897681) (.lf 65861527 65861527)) (.spT (.lf 55885834 55885834) (.lf 65855638 65855638))) (.spC (.spT (.lf 75825372 75825372) (.lf 80253529 81373251)) (.spT (.lf 75825443 75825443) (.lf 80253529 81373251)))) (.spT (.spC (.spT (.lf 55874863 55874863) (.lf 65850726 65850726)) (.spT (.lf 55864755 55864755) (.lf 65846775 65846775))) (.spC (.spT (.lf 75826588 75826588) (.lf 80253529 81373251)) (.spT (.lf 75828795 75828795) (.lf 80253529 81373251)))))) (.spC (.spC (.spT (.spC (.spT (.lf 55855498 55855498) (.lf 65843773 65843773)) (.spT (.lf 55847080 55847080) (.lf 65841707 65841707))) (.spC (.spT (.lf 75832048 75832048) (.lf 80253529 81358750)) (.spT (.lf 75836333 75836333) (.lf 80253529 81358750)))) (.spT (.spC (.spT (.lf 55839491 55839491) (.lf 65840564 65840564)) (.spT (.lf 55832718 55832718) (.lf 65840331 65840331))) (.spC (.spT (.lf 75841636 75841636) (.lf 80292734 81397956)) (.spT (.lf 75847945 75847945) (.lf 80292734 81397956))))) (.spC (.spT (.spC (.spT (.lf 55826751 55826751) (.lf 65840998 65840998)) (.spT (.lf 55821580 55821580) (.lf 65842551 65842551))) (.spC (.spT (.lf 75855244 75855244) (.lf 80292715 81397937)) (.spT (.lf 75863523 75863523) (.lf 80331920 81397937)))) (.spT (.spC (.spT (.lf 55817192 55817192) (.lf 65844980 65844980)) (.spT (.lf 55813579 55813579) (.lf 65848272 65848272))) (.spC (.spT (.lf 75872767 75872767) (.lf 80331939 81398052)) (.spT (.lf 75882965 75882965) (.lf 80371164 81437276))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) c4_B0a_sub_154_p0 c4_B0a_sub_154_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) c4_B0a_sub_154_p2 c4_B0a_sub_154_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) c4_B0a_sub_154_p4 c4_B0a_sub_154_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) c4_B0a_sub_154_p6 c4_B0a_sub_154_p7)))

private theorem c4_B0a_sub_155_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102380957 102380957) (.lf 122054687 122054687)) (.spT (.lf 102198279 102198279) (.lf 121864337 121864337))) (.spC (.spT (.lf 141728416 141728416) (.lf 149983067 153060266)) (.spT (.lf 141530396 141530396) (.lf 149763472 152840672)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102028347 102028347) (.lf 121688609 121688609)) (.spT (.lf 101870630 101870630) (.lf 121526890 121526890))) (.spC (.spT (.lf 141348870 141348870) (.lf 149617290 152756214)) (.spT (.lf 141183150 141183150) (.lf 149398338 152537262)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101724625 101724625) (.lf 121378607 121378607)) (.spT (.lf 101589860 101589860) (.lf 121243217 121243217))) (.spC (.spT (.lf 141032589 141032589) (.lf 149252191 152452913)) (.spT (.lf 140896575 140896575) (.lf 149106579 152307302)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101465888 101465888) (.lf 121120211 121120211)) (.spT (.lf 101352289 101352289) (.lf 121009106 121009106))) (.spC (.spT (.lf 140774533 140774533) (.lf 148961073 152170207)) (.spT (.lf 140665922 140665922) (.lf 148888374 152097507)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101248666 101248666) (.lf 120909446 120909446)) (.spT (.lf 101154642 101154642) (.lf 120820804 120820804))) (.spC (.spT (.lf 140570227 140570227) (.lf 148744814 151942793)) (.spT (.lf 140486965 140486965) (.lf 148599697 151870235)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101069863 101069863) (.lf 120742770 120742770)) (.spT (.lf 100993992 100993992) (.lf 120674961 120674961))) (.spC (.spT (.lf 140415677 140415677) (.lf 148599697 151869529)) (.spT (.lf 140355931 140355931) (.lf 148527210 151797042)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100926710 100926710) (.lf 120617013 120617013)) (.spT (.lf 100867717 100867717) (.lf 120568579 120568579))) (.spC (.spT (.lf 140307315 140307315) (.lf 148451169 151783801)) (.spT (.lf 140269441 140269441) (.lf 148378542 151711173)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_155_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100816724 100816724) (.lf 120529332 120529332)) (.spT (.lf 100773462 100773462) (.lf 120498962 120498962))) (.spC (.spT (.lf 140241940 140241940) (.lf 148378683 151710963)) (.spT (.lf 140224462 140224462) (.lf 148306091 151710963)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_155 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102380957 102380957) (.lf 122054687 122054687)) (.spT (.lf 102198279 102198279) (.lf 121864337 121864337))) (.spC (.spT (.lf 141728416 141728416) (.lf 149983067 153060266)) (.spT (.lf 141530396 141530396) (.lf 149763472 152840672)))) (.spT (.spC (.spT (.lf 102028347 102028347) (.lf 121688609 121688609)) (.spT (.lf 101870630 101870630) (.lf 121526890 121526890))) (.spC (.spT (.lf 141348870 141348870) (.lf 149617290 152756214)) (.spT (.lf 141183150 141183150) (.lf 149398338 152537262))))) (.spC (.spT (.spC (.spT (.lf 101724625 101724625) (.lf 121378607 121378607)) (.spT (.lf 101589860 101589860) (.lf 121243217 121243217))) (.spC (.spT (.lf 141032589 141032589) (.lf 149252191 152452913)) (.spT (.lf 140896575 140896575) (.lf 149106579 152307302)))) (.spT (.spC (.spT (.lf 101465888 101465888) (.lf 121120211 121120211)) (.spT (.lf 101352289 101352289) (.lf 121009106 121009106))) (.spC (.spT (.lf 140774533 140774533) (.lf 148961073 152170207)) (.spT (.lf 140665922 140665922) (.lf 148888374 152097507)))))) (.spC (.spC (.spT (.spC (.spT (.lf 101248666 101248666) (.lf 120909446 120909446)) (.spT (.lf 101154642 101154642) (.lf 120820804 120820804))) (.spC (.spT (.lf 140570227 140570227) (.lf 148744814 151942793)) (.spT (.lf 140486965 140486965) (.lf 148599697 151870235)))) (.spT (.spC (.spT (.lf 101069863 101069863) (.lf 120742770 120742770)) (.spT (.lf 100993992 100993992) (.lf 120674961 120674961))) (.spC (.spT (.lf 140415677 140415677) (.lf 148599697 151869529)) (.spT (.lf 140355931 140355931) (.lf 148527210 151797042))))) (.spC (.spT (.spC (.spT (.lf 100926710 100926710) (.lf 120617013 120617013)) (.spT (.lf 100867717 100867717) (.lf 120568579 120568579))) (.spC (.spT (.lf 140307315 140307315) (.lf 148451169 151783801)) (.spT (.lf 140269441 140269441) (.lf 148378542 151711173)))) (.spT (.spC (.spT (.lf 100816724 100816724) (.lf 120529332 120529332)) (.spT (.lf 100773462 100773462) (.lf 120498962 120498962))) (.spC (.spT (.lf 140241940 140241940) (.lf 148378683 151710963)) (.spT (.lf 140224462 140224462) (.lf 148306091 151710963))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B0a_sub_155_p0 c4_B0a_sub_155_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B0a_sub_155_p2 c4_B0a_sub_155_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B0a_sub_155_p4 c4_B0a_sub_155_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B0a_sub_155_p6 c4_B0a_sub_155_p7)))

private theorem c4_B0a_sub_156_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100737672 100737672) (.lf 120477174 120477174)) (.spT (.lf 100709109 100709109) (.lf 120463687 120463687))) (.spC (.spT (.lf 140216676 140216676) (.lf 148307469 151702213)) (.spT (.lf 140218265 140218265) (.lf 148380026 151774770)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100687539 100687539) (.lf 120458235 120458235)) (.spT (.lf 100672743 100672743) (.lf 120460566 120460566))) (.spC (.spT (.lf 140228931 140228931) (.lf 148379920 151712020)) (.spT (.lf 140248389 140248389) (.lf 148452513 151784613)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100664508 100664508) (.lf 120470438 120470438)) (.spT (.lf 100662635 100662635) (.lf 120487621 120487621))) (.spC (.spT (.lf 140276367 140276367) (.lf 148452406 151794461)) (.spT (.lf 140312608 140312608) (.lf 148525035 151794461)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100666931 100666931) (.lf 120511899 120511899)) (.spT (.lf 100677216 100677216) (.lf 120543062 120543062))) (.spC (.spT (.lf 140356866 140356866) (.lf 148635859 151867336)) (.spT (.lf 140408907 140408907) (.lf 148708400 151939877)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100693316 100693316) (.lf 120580912 120580912)) (.spT (.lf 100715064 100715064) (.lf 120625261 120625261))) (.spC (.spT (.lf 140468509 140468509) (.lf 148780799 151949854)) (.spT (.lf 140535459 140535459) (.lf 148853410 152022466)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100742303 100742303) (.lf 120675929 120675929)) (.spT (.lf 100774883 100774883) (.lf 120732742 120732742))) (.spC (.spT (.lf 140609554 140609554) (.lf 148926163 152095888)) (.spT (.lf 140690600 140690600) (.lf 148998846 152168571)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100812659 100812659) (.lf 120795537 120795537)) (.spT (.lf 100855494 100855494) (.lf 120864156 120864156))) (.spC (.spT (.lf 140778414 140778414) (.lf 149144388 152251906)) (.spT (.lf 140872819 140872819) (.lf 149217177 152397484)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_156_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100903256 100903256) (.lf 120938451 120938451)) (.spT (.lf 100955820 100955820) (.lf 121018278 121018278))) (.spC (.spT (.lf 140973646 140973646) (.lf 149397498 152471492)) (.spT (.lf 141080735 141080735) (.lf 149543536 152617531)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_156 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 100737672 100737672) (.lf 120477174 120477174)) (.spT (.lf 100709109 100709109) (.lf 120463687 120463687))) (.spC (.spT (.lf 140216676 140216676) (.lf 148307469 151702213)) (.spT (.lf 140218265 140218265) (.lf 148380026 151774770)))) (.spT (.spC (.spT (.lf 100687539 100687539) (.lf 120458235 120458235)) (.spT (.lf 100672743 100672743) (.lf 120460566 120460566))) (.spC (.spT (.lf 140228931 140228931) (.lf 148379920 151712020)) (.spT (.lf 140248389 140248389) (.lf 148452513 151784613))))) (.spC (.spT (.spC (.spT (.lf 100664508 100664508) (.lf 120470438 120470438)) (.spT (.lf 100662635 100662635) (.lf 120487621 120487621))) (.spC (.spT (.lf 140276367 140276367) (.lf 148452406 151794461)) (.spT (.lf 140312608 140312608) (.lf 148525035 151794461)))) (.spT (.spC (.spT (.lf 100666931 100666931) (.lf 120511899 120511899)) (.spT (.lf 100677216 100677216) (.lf 120543062 120543062))) (.spC (.spT (.lf 140356866 140356866) (.lf 148635859 151867336)) (.spT (.lf 140408907 140408907) (.lf 148708400 151939877)))))) (.spC (.spC (.spT (.spC (.spT (.lf 100693316 100693316) (.lf 120580912 120580912)) (.spT (.lf 100715064 100715064) (.lf 120625261 120625261))) (.spC (.spT (.lf 140468509 140468509) (.lf 148780799 151949854)) (.spT (.lf 140535459 140535459) (.lf 148853410 152022466)))) (.spT (.spC (.spT (.lf 100742303 100742303) (.lf 120675929 120675929)) (.spT (.lf 100774883 100774883) (.lf 120732742 120732742))) (.spC (.spT (.lf 140609554 140609554) (.lf 148926163 152095888)) (.spT (.lf 140690600 140690600) (.lf 148998846 152168571))))) (.spC (.spT (.spC (.spT (.lf 100812659 100812659) (.lf 120795537 120795537)) (.spT (.lf 100855494 100855494) (.lf 120864156 120864156))) (.spC (.spT (.lf 140778414 140778414) (.lf 149144388 152251906)) (.spT (.lf 140872819 140872819) (.lf 149217177 152397484)))) (.spT (.spC (.spT (.lf 100903256 100903256) (.lf 120938451 120938451)) (.spT (.lf 100955820 100955820) (.lf 121018278 121018278))) (.spC (.spT (.lf 140973646 140973646) (.lf 149397498 152471492)) (.spT (.lf 141080735 141080735) (.lf 149543536 152617531))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B0a_sub_156_p0 c4_B0a_sub_156_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B0a_sub_156_p2 c4_B0a_sub_156_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B0a_sub_156_p4 c4_B0a_sub_156_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B0a_sub_156_p6 c4_B0a_sub_156_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 55954078 55954078) (.lf 65895118 65895118)) (.spT (.lf 55938601 55938601) (.lf 65885185 65885185))) (.spC (.spT (.lf 75836157 75836157) (.lf 80214323 81373251)) (.spT (.lf 75831769 75831769) (.lf 80214323 81373251)))) (.spT (.spC (.spT (.lf 55924051 55924051) (.lf 65876286 65876286)) (.spT (.lf 55910416 55910416) (.lf 65868404 65868404))) (.spC (.spT (.lf 75828520 75828520) (.lf 80214323 81334046)) (.spT (.lf 75826393 75826393) (.lf 80214323 81334046))))) (.spC (.spT (.spC (.spT (.lf 55897681 55897681) (.lf 65861527 65861527)) (.spT (.lf 55885834 55885834) (.lf 65855638 65855638))) (.spC (.spT (.lf 75825372 75825372) (.lf 80253529 81373251)) (.spT (.lf 75825443 75825443) (.lf 80253529 81373251)))) (.spT (.spC (.spT (.lf 55874863 55874863) (.lf 65850726 65850726)) (.spT (.lf 55864755 55864755) (.lf 65846775 65846775))) (.spC (.spT (.lf 75826588 75826588) (.lf 80253529 81373251)) (.spT (.lf 75828795 75828795) (.lf 80253529 81373251)))))) (.spC (.spC (.spT (.spC (.spT (.lf 55855498 55855498) (.lf 65843773 65843773)) (.spT (.lf 55847080 55847080) (.lf 65841707 65841707))) (.spC (.spT (.lf 75832048 75832048) (.lf 80253529 81358750)) (.spT (.lf 75836333 75836333) (.lf 80253529 81358750)))) (.spT (.spC (.spT (.lf 55839491 55839491) (.lf 65840564 65840564)) (.spT (.lf 55832718 55832718) (.lf 65840331 65840331))) (.spC (.spT (.lf 75841636 75841636) (.lf 80292734 81397956)) (.spT (.lf 75847945 75847945) (.lf 80292734 81397956))))) (.spC (.spT (.spC (.spT (.lf 55826751 55826751) (.lf 65840998 65840998)) (.spT (.lf 55821580 55821580) (.lf 65842551 65842551))) (.spC (.spT (.lf 75855244 75855244) (.lf 80292715 81397937)) (.spT (.lf 75863523 75863523) (.lf 80331920 81397937)))) (.spT (.spC (.spT (.lf 55817192 55817192) (.lf 65844980 65844980)) (.spT (.lf 55813579 55813579) (.lf 65848272 65848272))) (.spC (.spT (.lf 75872767 75872767) (.lf 80331939 81398052)) (.spT (.lf 75882965 75882965) (.lf 80371164 81437276))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102380957 102380957) (.lf 122054687 122054687)) (.spT (.lf 102198279 102198279) (.lf 121864337 121864337))) (.spC (.spT (.lf 141728416 141728416) (.lf 149983067 153060266)) (.spT (.lf 141530396 141530396) (.lf 149763472 152840672)))) (.spT (.spC (.spT (.lf 102028347 102028347) (.lf 121688609 121688609)) (.spT (.lf 101870630 101870630) (.lf 121526890 121526890))) (.spC (.spT (.lf 141348870 141348870) (.lf 149617290 152756214)) (.spT (.lf 141183150 141183150) (.lf 149398338 152537262))))) (.spC (.spT (.spC (.spT (.lf 101724625 101724625) (.lf 121378607 121378607)) (.spT (.lf 101589860 101589860) (.lf 121243217 121243217))) (.spC (.spT (.lf 141032589 141032589) (.lf 149252191 152452913)) (.spT (.lf 140896575 140896575) (.lf 149106579 152307302)))) (.spT (.spC (.spT (.lf 101465888 101465888) (.lf 121120211 121120211)) (.spT (.lf 101352289 101352289) (.lf 121009106 121009106))) (.spC (.spT (.lf 140774533 140774533) (.lf 148961073 152170207)) (.spT (.lf 140665922 140665922) (.lf 148888374 152097507)))))) (.spC (.spC (.spT (.spC (.spT (.lf 101248666 101248666) (.lf 120909446 120909446)) (.spT (.lf 101154642 101154642) (.lf 120820804 120820804))) (.spC (.spT (.lf 140570227 140570227) (.lf 148744814 151942793)) (.spT (.lf 140486965 140486965) (.lf 148599697 151870235)))) (.spT (.spC (.spT (.lf 101069863 101069863) (.lf 120742770 120742770)) (.spT (.lf 100993992 100993992) (.lf 120674961 120674961))) (.spC (.spT (.lf 140415677 140415677) (.lf 148599697 151869529)) (.spT (.lf 140355931 140355931) (.lf 148527210 151797042))))) (.spC (.spT (.spC (.spT (.lf 100926710 100926710) (.lf 120617013 120617013)) (.spT (.lf 100867717 100867717) (.lf 120568579 120568579))) (.spC (.spT (.lf 140307315 140307315) (.lf 148451169 151783801)) (.spT (.lf 140269441 140269441) (.lf 148378542 151711173)))) (.spT (.spC (.spT (.lf 100816724 100816724) (.lf 120529332 120529332)) (.spT (.lf 100773462 100773462) (.lf 120498962 120498962))) (.spC (.spT (.lf 140241940 140241940) (.lf 148378683 151710963)) (.spT (.lf 140224462 140224462) (.lf 148306091 151710963))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 100737672 100737672) (.lf 120477174 120477174)) (.spT (.lf 100709109 100709109) (.lf 120463687 120463687))) (.spC (.spT (.lf 140216676 140216676) (.lf 148307469 151702213)) (.spT (.lf 140218265 140218265) (.lf 148380026 151774770)))) (.spT (.spC (.spT (.lf 100687539 100687539) (.lf 120458235 120458235)) (.spT (.lf 100672743 100672743) (.lf 120460566 120460566))) (.spC (.spT (.lf 140228931 140228931) (.lf 148379920 151712020)) (.spT (.lf 140248389 140248389) (.lf 148452513 151784613))))) (.spC (.spT (.spC (.spT (.lf 100664508 100664508) (.lf 120470438 120470438)) (.spT (.lf 100662635 100662635) (.lf 120487621 120487621))) (.spC (.spT (.lf 140276367 140276367) (.lf 148452406 151794461)) (.spT (.lf 140312608 140312608) (.lf 148525035 151794461)))) (.spT (.spC (.spT (.lf 100666931 100666931) (.lf 120511899 120511899)) (.spT (.lf 100677216 100677216) (.lf 120543062 120543062))) (.spC (.spT (.lf 140356866 140356866) (.lf 148635859 151867336)) (.spT (.lf 140408907 140408907) (.lf 148708400 151939877)))))) (.spC (.spC (.spT (.spC (.spT (.lf 100693316 100693316) (.lf 120580912 120580912)) (.spT (.lf 100715064 100715064) (.lf 120625261 120625261))) (.spC (.spT (.lf 140468509 140468509) (.lf 148780799 151949854)) (.spT (.lf 140535459 140535459) (.lf 148853410 152022466)))) (.spT (.spC (.spT (.lf 100742303 100742303) (.lf 120675929 120675929)) (.spT (.lf 100774883 100774883) (.lf 120732742 120732742))) (.spC (.spT (.lf 140609554 140609554) (.lf 148926163 152095888)) (.spT (.lf 140690600 140690600) (.lf 148998846 152168571))))) (.spC (.spT (.spC (.spT (.lf 100812659 100812659) (.lf 120795537 120795537)) (.spT (.lf 100855494 100855494) (.lf 120864156 120864156))) (.spC (.spT (.lf 140778414 140778414) (.lf 149144388 152251906)) (.spT (.lf 140872819 140872819) (.lf 149217177 152397484)))) (.spT (.spC (.spT (.lf 100903256 100903256) (.lf 120938451 120938451)) (.spT (.lf 100955820 100955820) (.lf 121018278 121018278))) (.spC (.spT (.lf 140973646 140973646) (.lf 149397498 152471492)) (.spT (.lf 141080735 141080735) (.lf 149543536 152617531))))))) = true) :=
  ⟨c4_B0a_sub_154, c4_B0a_sub_155, c4_B0a_sub_156⟩
