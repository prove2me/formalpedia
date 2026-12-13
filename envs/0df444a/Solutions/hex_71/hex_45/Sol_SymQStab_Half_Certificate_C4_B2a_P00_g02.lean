-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:10.46047+00:00
-- url     : https://prove2.me/submissions/7383866e-2842-4a4e-97d4-5c51a7f13762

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_8_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 51239973 61653435) (.lf 51239973 61653435)) (.lf 58822570 70959349)) (.lf 58593688 70673247)) (.spC (.lf 57911043 69763054) (.lf 57797936 69593393))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54905615 54905615) (.lf 57572575 69255352)) (.spT (.lf 54597377 54597377) (.lf 57292007 68862557))) (.spC (.spT (.lf 54309749 54309749) (.lf 57069514 68528653)) (.spT (.lf 54041011 54041011) (.lf 56847021 68222725)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53789626 53789626) (.lf 56630606 67922076)) (.spT (.lf 53554216 53554216) (.lf 56465019 67646099))) (.spC (.spT (.lf 53333545 53333545) (.lf 56244882 67425962)) (.spT (.lf 53126497 53126497) (.lf 56107699 67179033)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52932064 52932064) (.lf 55942809 66931591)) (.spT (.lf 52749334 52749334) (.lf 55806429 66740660))) (.spC (.spT (.lf 52577478 52577478) (.lf 55643040 66522772)) (.spT (.lf 52415743 52415743) (.lf 55534468 66332771)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52263440 52263440) (.lf 55441690 66166411)) (.spT (.lf 52119943 52119943) (.lf 55333511 66031187))) (.spC (.spT (.lf 51984676 51984676) (.lf 55225543 65869130)) (.spT (.lf 51857113 51857113) (.lf 55117786 65707494)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51736769 51736769) (.lf 55037334 65573360)) (.spT (.lf 51623199 51623199) (.lf 54956792 65439123))) (.spC (.spT (.lf 51515993 51515993) (.lf 54876380 65305134)) (.spT (.lf 51414771 51414771) (.lf 54796034 65198006)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p6 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51319184 51319184) (.lf 54742153 65063515)) (.spT (.lf 51228905 51228905) (.lf 54688746 64983404))) (.spC (.spT (.lf 51143636 51143636) (.lf 54608714 64876708)) (.spT (.lf 51063096 51063096) (.lf 54582049 64796714)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_8_p7 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50987027 50987027) (.lf 54528837 64716890)) (.spT (.lf 50915185 50915185) (.lf 54475639 64610492))) (.spC (.spT (.lf 50847348 50847348) (.lf 54422440 64530668)) (.spT (.lf 50783303 50783303) (.lf 54395866 64477521)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_8 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 51239973 61653435) (.lf 51239973 61653435)) (.lf 58822570 70959349)) (.lf 58593688 70673247)) (.spC (.lf 57911043 69763054) (.lf 57797936 69593393))) (.spC (.spC (.spT (.lf 54905615 54905615) (.lf 57572575 69255352)) (.spT (.lf 54597377 54597377) (.lf 57292007 68862557))) (.spC (.spT (.lf 54309749 54309749) (.lf 57069514 68528653)) (.spT (.lf 54041011 54041011) (.lf 56847021 68222725))))) (.spC (.spC (.spC (.spT (.lf 53789626 53789626) (.lf 56630606 67922076)) (.spT (.lf 53554216 53554216) (.lf 56465019 67646099))) (.spC (.spT (.lf 53333545 53333545) (.lf 56244882 67425962)) (.spT (.lf 53126497 53126497) (.lf 56107699 67179033)))) (.spC (.spC (.spT (.lf 52932064 52932064) (.lf 55942809 66931591)) (.spT (.lf 52749334 52749334) (.lf 55806429 66740660))) (.spC (.spT (.lf 52577478 52577478) (.lf 55643040 66522772)) (.spT (.lf 52415743 52415743) (.lf 55534468 66332771)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52263440 52263440) (.lf 55441690 66166411)) (.spT (.lf 52119943 52119943) (.lf 55333511 66031187))) (.spC (.spT (.lf 51984676 51984676) (.lf 55225543 65869130)) (.spT (.lf 51857113 51857113) (.lf 55117786 65707494)))) (.spC (.spC (.spT (.lf 51736769 51736769) (.lf 55037334 65573360)) (.spT (.lf 51623199 51623199) (.lf 54956792 65439123))) (.spC (.spT (.lf 51515993 51515993) (.lf 54876380 65305134)) (.spT (.lf 51414771 51414771) (.lf 54796034 65198006))))) (.spC (.spC (.spC (.spT (.lf 51319184 51319184) (.lf 54742153 65063515)) (.spT (.lf 51228905 51228905) (.lf 54688746 64983404))) (.spC (.spT (.lf 51143636 51143636) (.lf 54608714 64876708)) (.spT (.lf 51063096 51063096) (.lf 54582049 64796714)))) (.spC (.spC (.spT (.lf 50987027 50987027) (.lf 54528837 64716890)) (.spT (.lf 50915185 50915185) (.lf 54475639 64610492))) (.spC (.spT (.lf 50847348 50847348) (.lf 54422440 64530668)) (.spT (.lf 50783303 50783303) (.lf 54395866 64477521))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B2a_sub_8_p0 c4_B2a_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B2a_sub_8_p2 c4_B2a_sub_8_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B2a_sub_8_p4 c4_B2a_sub_8_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B2a_sub_8_p6 c4_B2a_sub_8_p7)))

private theorem c4_B2a_sub_9_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 89129783 108339779) (.lf 89129783 108339779)) (.lf 103714656 126976006)) (.spT (.lf 97517469 97517469) (.lf 103209224 126066229))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_9_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 96902530 96902530) (.lf 102706739 125261958)) (.spT (.lf 96384342 96384342) (.lf 102406427 124661334))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_9_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95946974 95946974) (.lf 102108632 124165845)) (.spT (.lf 95577712 95577712) (.lf 101809777 123617945))) (.spC (.spT (.lf 95266293 95266293) (.lf 101611994 123271413)) (.spT (.lf 95004348 95004348) (.lf 101512861 122924446)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_9_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94784986 94784986) (.lf 101368888 122634650)) (.spT (.lf 94602489 94602489) (.lf 101269943 122387289))) (.spC (.spT (.lf 94452073 94452073) (.lf 101220567 122189689)) (.spT (.lf 94329706 94329706) (.lf 101220567 122041416)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_9_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94231972 94231972) (.lf 101220567 121942568)) (.spT (.lf 94155957 94155957) (.lf 101220567 121843720))) (.spC (.spT (.lf 94099161 94099161) (.lf 101220543 121744896)) (.spT (.lf 94059430 94059430) (.lf 101269991 121695448)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_9 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 89129783 108339779) (.lf 89129783 108339779)) (.lf 103714656 126976006)) (.spT (.lf 97517469 97517469) (.lf 103209224 126066229))) (.spC (.spT (.lf 96902530 96902530) (.lf 102706739 125261958)) (.spT (.lf 96384342 96384342) (.lf 102406427 124661334)))) (.spC (.spC (.spT (.lf 95946974 95946974) (.lf 102108632 124165845)) (.spT (.lf 95577712 95577712) (.lf 101809777 123617945))) (.spC (.spT (.lf 95266293 95266293) (.lf 101611994 123271413)) (.spT (.lf 95004348 95004348) (.lf 101512861 122924446))))) (.spC (.spC (.spC (.spT (.lf 94784986 94784986) (.lf 101368888 122634650)) (.spT (.lf 94602489 94602489) (.lf 101269943 122387289))) (.spC (.spT (.lf 94452073 94452073) (.lf 101220567 122189689)) (.spT (.lf 94329706 94329706) (.lf 101220567 122041416)))) (.spC (.spC (.spT (.lf 94231972 94231972) (.lf 101220567 121942568)) (.spT (.lf 94155957 94155957) (.lf 101220567 121843720))) (.spC (.spT (.lf 94099161 94099161) (.lf 101220543 121744896)) (.spT (.lf 94059430 94059430) (.lf 101269991 121695448)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B2a_sub_9_p0 c4_B2a_sub_9_p1) c4_B2a_sub_9_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B2a_sub_9_p3 c4_B2a_sub_9_p4))

private theorem c4_B2a_sub_10_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 162944971 202705842) (.lf 162944971 202705842)) (.lf 192230012 241752564)) (.spT (.lf 180995073 180995073) (.lf 191667936 240253694))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_10_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 180379340 180379340) (.lf 191481308 239132829)) (.spT (.lf 180064601 180064601) (.lf 191574805 238571848))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_10_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 179965717 179965717) (.lf 191853834 238290536)) (.spT (.lf 180025179 180025179) (.lf 192228915 238196766))) (.spC (.spT (.lf 180202920 180202920) (.lf 192698225 238384489)) (.spT (.lf 180470297 180470297) (.lf 193263598 238572947)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_10 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 162944971 202705842) (.lf 162944971 202705842)) (.lf 192230012 241752564)) (.spT (.lf 180995073 180995073) (.lf 191667936 240253694))) (.spC (.spT (.lf 180379340 180379340) (.lf 191481308 239132829)) (.spT (.lf 180064601 180064601) (.lf 191574805 238571848)))) (.spC (.spC (.spT (.lf 179965717 179965717) (.lf 191853834 238290536)) (.spT (.lf 180025179 180025179) (.lf 192228915 238196766))) (.spC (.spT (.lf 180202920 180202920) (.lf 192698225 238384489)) (.spT (.lf 180470297 180470297) (.lf 193263598 238572947))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B2a_sub_10_p0 c4_B2a_sub_10_p1) c4_B2a_sub_10_p2)

private theorem c4_B2a_sub_11_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 306998419 400299928) (.lf 306998419 400299928)) (.lf 363849979 482734688)) (.spT (.lf 307897829 398104147) (.lf 364915945 480780416))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_11_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 309287093 398603661) (.lf 367412974 481128060)) (.spT (.lf 312436106 400120478) (.lf 370294645 482568895))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_11 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 306998419 400299928) (.lf 306998419 400299928)) (.lf 363849979 482734688)) (.spT (.lf 307897829 398104147) (.lf 364915945 480780416))) (.spC (.spT (.lf 309287093 398603661) (.lf 367412974 481128060)) (.spT (.lf 312436106 400120478) (.lf 370294645 482568895)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B2a_sub_11_p0 c4_B2a_sub_11_p1)

theorem c4_B2a_sub_12 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 585752434 832038408) (.lf 585752434 832038408)) (.lf 687856070 1014750177)) (.spT (.spC (.lf 592831125 831688974) (.lf 592831125 831688974)) (.lf 699376812 1017460940))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_13 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1098767764 1847231585) (.lf 1098767764 1847231585)) (.lf 1278566125 2306716286)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_15_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 17227703 20178680) (.lf 17227703 20178680)) (.lf 21203326 24899734)) (.spT (.spC (.lf 17093635 19998849) (.lf 17093635 19998849)) (.lf 21038320 24683163))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16797315 19738750) (.lf 16797315 19738750)) (.lf 20874333 24468091)) (.spT (.spC (.lf 16650399 19577254) (.spT (.lf 15961431 15961431) (.lf 16682920 19528473))) (.lf 20691758 24265230))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15868931 15868931) (.lf 16601663 19436069)) (.spT (.lf 15777801 15777801) (.lf 16504766 19331097))) (.lf 20550916 24084061)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15688008 15688008) (.lf 16440420 19248293)) (.spT (.lf 15599525 15599525) (.lf 16360301 19136126))) (.lf 20390987 23884150)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p4 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15512322 15512322) (.lf 16280677 19043175)) (.spT (.lf 15426371 15426371) (.lf 16209131 18955730))) (.lf 20232297 23705624)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p5 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15341646 15341646) (.lf 16138234 18866210)) (.spT (.lf 15258121 15258121) (.lf 16059280 18771465))) (.lf 20094529 23528493)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p6 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15175770 15175770) (.lf 15984862 18685368)) (.spT (.lf 15094568 15094568) (.lf 15906811 18599512))) (.lf 19961584 23356059)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p7 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15014491 15014491) (.lf 15844808 18513502)) (.spT (.lf 14935516 14935516) (.lf 15775414 18428688))) (.lf 19815950 23181298)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p8 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14857621 14857621) (.lf 15713887 18342716)) (.spT (.lf 14780783 14780783) (.lf 15637308 18258480))) (.lf 19680948 23017301)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p9 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14704980 14704980) (.lf 15568824 18179039)) (.spT (.lf 14630193 14630193) (.lf 15507948 18102945))) (.lf 19556445 22854490)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p10 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14556400 14556400) (.lf 15438489 18010892)) (.spT (.lf 14483582 14483582) (.lf 15363618 17936021))) (.lf 19432769 22702291)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p11 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14411719 14411719) (.lf 15296186 17859509)) (.spT (.lf 14340793 14340793) (.lf 15251547 17785112))) (.lf 19309836 22550990)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p12 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14270785 14270785) (.lf 15184493 17708143)) (.spT (.lf 14201679 14201679) (.lf 15125352 17634217))) (.lf 19187501 22400497)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_15_p13 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14133455 14133455) (.lf 15059052 17559052)) (.spT (.lf 14066098 14066098) (.lf 15000285 17485593))) (.lf 19066120 22251105)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_15 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17227703 20178680) (.lf 17227703 20178680)) (.lf 21203326 24899734)) (.spT (.spC (.lf 17093635 19998849) (.lf 17093635 19998849)) (.lf 21038320 24683163))) (.spC (.spT (.spC (.lf 16797315 19738750) (.lf 16797315 19738750)) (.lf 20874333 24468091)) (.spT (.spC (.lf 16650399 19577254) (.spT (.lf 15961431 15961431) (.lf 16682920 19528473))) (.lf 20691758 24265230)))) (.spC (.spC (.spT (.spC (.spT (.lf 15868931 15868931) (.lf 16601663 19436069)) (.spT (.lf 15777801 15777801) (.lf 16504766 19331097))) (.lf 20550916 24084061)) (.spT (.spC (.spT (.lf 15688008 15688008) (.lf 16440420 19248293)) (.spT (.lf 15599525 15599525) (.lf 16360301 19136126))) (.lf 20390987 23884150))) (.spC (.spT (.spC (.spT (.lf 15512322 15512322) (.lf 16280677 19043175)) (.spT (.lf 15426371 15426371) (.lf 16209131 18955730))) (.lf 20232297 23705624)) (.spT (.spC (.spT (.lf 15341646 15341646) (.lf 16138234 18866210)) (.spT (.lf 15258121 15258121) (.lf 16059280 18771465))) (.lf 20094529 23528493))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15175770 15175770) (.lf 15984862 18685368)) (.spT (.lf 15094568 15094568) (.lf 15906811 18599512))) (.lf 19961584 23356059)) (.spT (.spC (.spT (.lf 15014491 15014491) (.lf 15844808 18513502)) (.spT (.lf 14935516 14935516) (.lf 15775414 18428688))) (.lf 19815950 23181298))) (.spC (.spT (.spC (.spT (.lf 14857621 14857621) (.lf 15713887 18342716)) (.spT (.lf 14780783 14780783) (.lf 15637308 18258480))) (.lf 19680948 23017301)) (.spT (.spC (.spT (.lf 14704980 14704980) (.lf 15568824 18179039)) (.spT (.lf 14630193 14630193) (.lf 15507948 18102945))) (.lf 19556445 22854490)))) (.spC (.spC (.spT (.spC (.spT (.lf 14556400 14556400) (.lf 15438489 18010892)) (.spT (.lf 14483582 14483582) (.lf 15363618 17936021))) (.lf 19432769 22702291)) (.spT (.spC (.spT (.lf 14411719 14411719) (.lf 15296186 17859509)) (.spT (.lf 14340793 14340793) (.lf 15251547 17785112))) (.lf 19309836 22550990))) (.spC (.spT (.spC (.spT (.lf 14270785 14270785) (.lf 15184493 17708143)) (.spT (.lf 14201679 14201679) (.lf 15125352 17634217))) (.lf 19187501 22400497)) (.spT (.spC (.spT (.lf 14133455 14133455) (.lf 15059052 17559052)) (.spT (.lf 14066098 14066098) (.lf 15000285 17485593))) (.lf 19066120 22251105)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p0 c4_B2a_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p2 c4_B2a_sub_15_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p4 c4_B2a_sub_15_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p6 c4_B2a_sub_15_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p8 c4_B2a_sub_15_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p10 c4_B2a_sub_15_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B2a_sub_15_p12 c4_B2a_sub_15_p13))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 51239973 61653435) (.lf 51239973 61653435)) (.lf 58822570 70959349)) (.lf 58593688 70673247)) (.spC (.lf 57911043 69763054) (.lf 57797936 69593393))) (.spC (.spC (.spT (.lf 54905615 54905615) (.lf 57572575 69255352)) (.spT (.lf 54597377 54597377) (.lf 57292007 68862557))) (.spC (.spT (.lf 54309749 54309749) (.lf 57069514 68528653)) (.spT (.lf 54041011 54041011) (.lf 56847021 68222725))))) (.spC (.spC (.spC (.spT (.lf 53789626 53789626) (.lf 56630606 67922076)) (.spT (.lf 53554216 53554216) (.lf 56465019 67646099))) (.spC (.spT (.lf 53333545 53333545) (.lf 56244882 67425962)) (.spT (.lf 53126497 53126497) (.lf 56107699 67179033)))) (.spC (.spC (.spT (.lf 52932064 52932064) (.lf 55942809 66931591)) (.spT (.lf 52749334 52749334) (.lf 55806429 66740660))) (.spC (.spT (.lf 52577478 52577478) (.lf 55643040 66522772)) (.spT (.lf 52415743 52415743) (.lf 55534468 66332771)))))) (.spC (.spC (.spC (.spC (.spT (.lf 52263440 52263440) (.lf 55441690 66166411)) (.spT (.lf 52119943 52119943) (.lf 55333511 66031187))) (.spC (.spT (.lf 51984676 51984676) (.lf 55225543 65869130)) (.spT (.lf 51857113 51857113) (.lf 55117786 65707494)))) (.spC (.spC (.spT (.lf 51736769 51736769) (.lf 55037334 65573360)) (.spT (.lf 51623199 51623199) (.lf 54956792 65439123))) (.spC (.spT (.lf 51515993 51515993) (.lf 54876380 65305134)) (.spT (.lf 51414771 51414771) (.lf 54796034 65198006))))) (.spC (.spC (.spC (.spT (.lf 51319184 51319184) (.lf 54742153 65063515)) (.spT (.lf 51228905 51228905) (.lf 54688746 64983404))) (.spC (.spT (.lf 51143636 51143636) (.lf 54608714 64876708)) (.spT (.lf 51063096 51063096) (.lf 54582049 64796714)))) (.spC (.spC (.spT (.lf 50987027 50987027) (.lf 54528837 64716890)) (.spT (.lf 50915185 50915185) (.lf 54475639 64610492))) (.spC (.spT (.lf 50847348 50847348) (.lf 54422440 64530668)) (.spT (.lf 50783303 50783303) (.lf 54395866 64477521))))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 89129783 108339779) (.lf 89129783 108339779)) (.lf 103714656 126976006)) (.spT (.lf 97517469 97517469) (.lf 103209224 126066229))) (.spC (.spT (.lf 96902530 96902530) (.lf 102706739 125261958)) (.spT (.lf 96384342 96384342) (.lf 102406427 124661334)))) (.spC (.spC (.spT (.lf 95946974 95946974) (.lf 102108632 124165845)) (.spT (.lf 95577712 95577712) (.lf 101809777 123617945))) (.spC (.spT (.lf 95266293 95266293) (.lf 101611994 123271413)) (.spT (.lf 95004348 95004348) (.lf 101512861 122924446))))) (.spC (.spC (.spC (.spT (.lf 94784986 94784986) (.lf 101368888 122634650)) (.spT (.lf 94602489 94602489) (.lf 101269943 122387289))) (.spC (.spT (.lf 94452073 94452073) (.lf 101220567 122189689)) (.spT (.lf 94329706 94329706) (.lf 101220567 122041416)))) (.spC (.spC (.spT (.lf 94231972 94231972) (.lf 101220567 121942568)) (.spT (.lf 94155957 94155957) (.lf 101220567 121843720))) (.spC (.spT (.lf 94099161 94099161) (.lf 101220543 121744896)) (.spT (.lf 94059430 94059430) (.lf 101269991 121695448)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 162944971 202705842) (.lf 162944971 202705842)) (.lf 192230012 241752564)) (.spT (.lf 180995073 180995073) (.lf 191667936 240253694))) (.spC (.spT (.lf 180379340 180379340) (.lf 191481308 239132829)) (.spT (.lf 180064601 180064601) (.lf 191574805 238571848)))) (.spC (.spC (.spT (.lf 179965717 179965717) (.lf 191853834 238290536)) (.spT (.lf 180025179 180025179) (.lf 192228915 238196766))) (.spC (.spT (.lf 180202920 180202920) (.lf 192698225 238384489)) (.spT (.lf 180470297 180470297) (.lf 193263598 238572947))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 306998419 400299928) (.lf 306998419 400299928)) (.lf 363849979 482734688)) (.spT (.lf 307897829 398104147) (.lf 364915945 480780416))) (.spC (.spT (.lf 309287093 398603661) (.lf 367412974 481128060)) (.spT (.lf 312436106 400120478) (.lf 370294645 482568895)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 585752434 832038408) (.lf 585752434 832038408)) (.lf 687856070 1014750177)) (.spT (.spC (.lf 592831125 831688974) (.lf 592831125 831688974)) (.lf 699376812 1017460940))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1098767764 1847231585) (.lf 1098767764 1847231585)) (.lf 1278566125 2306716286)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17227703 20178680) (.lf 17227703 20178680)) (.lf 21203326 24899734)) (.spT (.spC (.lf 17093635 19998849) (.lf 17093635 19998849)) (.lf 21038320 24683163))) (.spC (.spT (.spC (.lf 16797315 19738750) (.lf 16797315 19738750)) (.lf 20874333 24468091)) (.spT (.spC (.lf 16650399 19577254) (.spT (.lf 15961431 15961431) (.lf 16682920 19528473))) (.lf 20691758 24265230)))) (.spC (.spC (.spT (.spC (.spT (.lf 15868931 15868931) (.lf 16601663 19436069)) (.spT (.lf 15777801 15777801) (.lf 16504766 19331097))) (.lf 20550916 24084061)) (.spT (.spC (.spT (.lf 15688008 15688008) (.lf 16440420 19248293)) (.spT (.lf 15599525 15599525) (.lf 16360301 19136126))) (.lf 20390987 23884150))) (.spC (.spT (.spC (.spT (.lf 15512322 15512322) (.lf 16280677 19043175)) (.spT (.lf 15426371 15426371) (.lf 16209131 18955730))) (.lf 20232297 23705624)) (.spT (.spC (.spT (.lf 15341646 15341646) (.lf 16138234 18866210)) (.spT (.lf 15258121 15258121) (.lf 16059280 18771465))) (.lf 20094529 23528493))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15175770 15175770) (.lf 15984862 18685368)) (.spT (.lf 15094568 15094568) (.lf 15906811 18599512))) (.lf 19961584 23356059)) (.spT (.spC (.spT (.lf 15014491 15014491) (.lf 15844808 18513502)) (.spT (.lf 14935516 14935516) (.lf 15775414 18428688))) (.lf 19815950 23181298))) (.spC (.spT (.spC (.spT (.lf 14857621 14857621) (.lf 15713887 18342716)) (.spT (.lf 14780783 14780783) (.lf 15637308 18258480))) (.lf 19680948 23017301)) (.spT (.spC (.spT (.lf 14704980 14704980) (.lf 15568824 18179039)) (.spT (.lf 14630193 14630193) (.lf 15507948 18102945))) (.lf 19556445 22854490)))) (.spC (.spC (.spT (.spC (.spT (.lf 14556400 14556400) (.lf 15438489 18010892)) (.spT (.lf 14483582 14483582) (.lf 15363618 17936021))) (.lf 19432769 22702291)) (.spT (.spC (.spT (.lf 14411719 14411719) (.lf 15296186 17859509)) (.spT (.lf 14340793 14340793) (.lf 15251547 17785112))) (.lf 19309836 22550990))) (.spC (.spT (.spC (.spT (.lf 14270785 14270785) (.lf 15184493 17708143)) (.spT (.lf 14201679 14201679) (.lf 15125352 17634217))) (.lf 19187501 22400497)) (.spT (.spC (.spT (.lf 14133455 14133455) (.lf 15059052 17559052)) (.spT (.lf 14066098 14066098) (.lf 15000285 17485593))) (.lf 19066120 22251105)))))) = true) :=
  ⟨c4_B2a_sub_8, c4_B2a_sub_9, c4_B2a_sub_10, c4_B2a_sub_11, c4_B2a_sub_12, c4_B2a_sub_13, c4_B2a_bot_s0_2, c4_B2a_sub_15⟩
