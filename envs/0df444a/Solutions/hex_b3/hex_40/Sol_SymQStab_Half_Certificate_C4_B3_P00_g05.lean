-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P00_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:35.399756+00:00
-- url     : https://prove2.me/submissions/6a943b3b-b7bf-418e-983d-dcebcd68d388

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_19_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59178108 59178108) (.lf 58578617 77319305)) (.spT (.lf 58871791 58871791) (.lf 58350240 76919645))) (.spC (.spT (.lf 58589242 58589242) (.lf 58179347 76577914)) (.spT (.lf 58328312 58328312) (.lf 58009232 76237684)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58087098 58087098) (.lf 57867795 75954809)) (.spT (.lf 57863912 57863912) (.lf 57726586 75672390))) (.spC (.spT (.lf 57657246 57657246) (.lf 57586282 75419695)) (.spT (.lf 57465753 57465753) (.lf 57473919 75194968)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57288226 57288226) (.lf 57362472 74970784)) (.spT (.lf 57123579 57123579) (.lf 57278486 74746821))) (.spC (.spT (.lf 56970831 56970831) (.lf 57166832 74579313)) (.spT (.lf 56829099 56829099) (.lf 57111005 74383918)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56697579 56697579) (.lf 57027564 74217198)) (.spT (.lf 56575544 56575544) (.lf 56999732 74078039))) (.spC (.spT (.lf 56462331 56462331) (.lf 56916290 73939042)) (.spT (.lf 56357336 56357336) (.lf 56888513 73800154)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p4 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56260005 56260005) (.lf 56810630 73670447)) (.spT (.lf 56169834 56169834) (.lf 56782891 73559489))) (.spC (.spT (.lf 56086359 56086359) (.lf 56755178 73448598)) (.spT (.lf 56009154 56009154) (.lf 56755178 73365461)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p5 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55937826 55937826) (.lf 56727344 73282039)) (.spT (.lf 55872015 55872015) (.lf 56699645 73171243))) (.spC (.spT (.lf 55811386 55811386) (.lf 56699672 73115954)) (.spT (.lf 55755633 55755633) (.lf 56672000 73032938)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p6 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55704468 55704468) (.lf 56672216 72977972)) (.spT (.lf 55657628 55657628) (.lf 56672216 72894956))) (.spC (.spT (.lf 55614868 55614868) (.lf 56672216 72839612)) (.spT (.lf 55575958 55575958) (.lf 56672216 72784268)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_19_p7 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55540686 55540686) (.lf 56672203 72756610)) (.spT (.lf 55508855 55508855) (.lf 56672203 72701266))) (.spC (.spT (.lf 55480281 55480281) (.lf 56699888 72673567)) (.spT (.lf 55454790 55454790) (.lf 56699888 72618196)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_19 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59178108 59178108) (.lf 58578617 77319305)) (.spT (.lf 58871791 58871791) (.lf 58350240 76919645))) (.spC (.spT (.lf 58589242 58589242) (.lf 58179347 76577914)) (.spT (.lf 58328312 58328312) (.lf 58009232 76237684)))) (.spC (.spC (.spT (.lf 58087098 58087098) (.lf 57867795 75954809)) (.spT (.lf 57863912 57863912) (.lf 57726586 75672390))) (.spC (.spT (.lf 57657246 57657246) (.lf 57586282 75419695)) (.spT (.lf 57465753 57465753) (.lf 57473919 75194968))))) (.spC (.spC (.spC (.spT (.lf 57288226 57288226) (.lf 57362472 74970784)) (.spT (.lf 57123579 57123579) (.lf 57278486 74746821))) (.spC (.spT (.lf 56970831 56970831) (.lf 57166832 74579313)) (.spT (.lf 56829099 56829099) (.lf 57111005 74383918)))) (.spC (.spC (.spT (.lf 56697579 56697579) (.lf 57027564 74217198)) (.spT (.lf 56575544 56575544) (.lf 56999732 74078039))) (.spC (.spT (.lf 56462331 56462331) (.lf 56916290 73939042)) (.spT (.lf 56357336 56357336) (.lf 56888513 73800154)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56260005 56260005) (.lf 56810630 73670447)) (.spT (.lf 56169834 56169834) (.lf 56782891 73559489))) (.spC (.spT (.lf 56086359 56086359) (.lf 56755178 73448598)) (.spT (.lf 56009154 56009154) (.lf 56755178 73365461)))) (.spC (.spC (.spT (.lf 55937826 55937826) (.lf 56727344 73282039)) (.spT (.lf 55872015 55872015) (.lf 56699645 73171243))) (.spC (.spT (.lf 55811386 55811386) (.lf 56699672 73115954)) (.spT (.lf 55755633 55755633) (.lf 56672000 73032938))))) (.spC (.spC (.spC (.spT (.lf 55704468 55704468) (.lf 56672216 72977972)) (.spT (.lf 55657628 55657628) (.lf 56672216 72894956))) (.spC (.spT (.lf 55614868 55614868) (.lf 56672216 72839612)) (.spT (.lf 55575958 55575958) (.lf 56672216 72784268)))) (.spC (.spC (.spT (.lf 55540686 55540686) (.lf 56672203 72756610)) (.spT (.lf 55508855 55508855) (.lf 56672203 72701266))) (.spC (.spT (.lf 55480281 55480281) (.lf 56699888 72673567)) (.spT (.lf 55454790 55454790) (.lf 56699888 72618196))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B3_sub_19_p0 c4_B3_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B3_sub_19_p2 c4_B3_sub_19_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B3_sub_19_p4 c4_B3_sub_19_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B3_sub_19_p6 c4_B3_sub_19_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59178108 59178108) (.lf 58578617 77319305)) (.spT (.lf 58871791 58871791) (.lf 58350240 76919645))) (.spC (.spT (.lf 58589242 58589242) (.lf 58179347 76577914)) (.spT (.lf 58328312 58328312) (.lf 58009232 76237684)))) (.spC (.spC (.spT (.lf 58087098 58087098) (.lf 57867795 75954809)) (.spT (.lf 57863912 57863912) (.lf 57726586 75672390))) (.spC (.spT (.lf 57657246 57657246) (.lf 57586282 75419695)) (.spT (.lf 57465753 57465753) (.lf 57473919 75194968))))) (.spC (.spC (.spC (.spT (.lf 57288226 57288226) (.lf 57362472 74970784)) (.spT (.lf 57123579 57123579) (.lf 57278486 74746821))) (.spC (.spT (.lf 56970831 56970831) (.lf 57166832 74579313)) (.spT (.lf 56829099 56829099) (.lf 57111005 74383918)))) (.spC (.spC (.spT (.lf 56697579 56697579) (.lf 57027564 74217198)) (.spT (.lf 56575544 56575544) (.lf 56999732 74078039))) (.spC (.spT (.lf 56462331 56462331) (.lf 56916290 73939042)) (.spT (.lf 56357336 56357336) (.lf 56888513 73800154)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56260005 56260005) (.lf 56810630 73670447)) (.spT (.lf 56169834 56169834) (.lf 56782891 73559489))) (.spC (.spT (.lf 56086359 56086359) (.lf 56755178 73448598)) (.spT (.lf 56009154 56009154) (.lf 56755178 73365461)))) (.spC (.spC (.spT (.lf 55937826 55937826) (.lf 56727344 73282039)) (.spT (.lf 55872015 55872015) (.lf 56699645 73171243))) (.spC (.spT (.lf 55811386 55811386) (.lf 56699672 73115954)) (.spT (.lf 55755633 55755633) (.lf 56672000 73032938))))) (.spC (.spC (.spC (.spT (.lf 55704468 55704468) (.lf 56672216 72977972)) (.spT (.lf 55657628 55657628) (.lf 56672216 72894956))) (.spC (.spT (.lf 55614868 55614868) (.lf 56672216 72839612)) (.spT (.lf 55575958 55575958) (.lf 56672216 72784268)))) (.spC (.spC (.spT (.lf 55540686 55540686) (.lf 56672203 72756610)) (.spT (.lf 55508855 55508855) (.lf 56672203 72701266))) (.spC (.spT (.lf 55480281 55480281) (.lf 56699888 72673567)) (.spT (.lf 55454790 55454790) (.lf 56699888 72618196))))))) = true) :=
  c4_B3_sub_19
