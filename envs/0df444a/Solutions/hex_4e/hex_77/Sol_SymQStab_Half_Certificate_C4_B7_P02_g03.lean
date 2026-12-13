-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:09.384003+00:00
-- url     : https://prove2.me/submissions/7449cc7a-2151-4525-984c-917bb181c10d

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_64_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 39104761 54511245) (.lf 39104761 54511245)) (.spC (.lf 38952306 53977652) (.lf 38952306 53977652))) (.spC (.spC (.lf 38800444 53484100) (.lf 38800444 53484100)) (.spC (.lf 38649175 52992477) (.lf 38649175 52992477)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38573979 52615468) (.lf 38536309 52502458)) (.spC (.lf 38461190 52201907) (.spC (.lf 38442410 52126787) (.lf 38442410 52126787)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38386143 51939263) (.lf 38386143 51939263)) (.spC (.lf 38367400 51770574) (.lf 38348666 51714371))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38348547 51601903) (.spT (.lf 33821516 45409967) (.lf 38311097 51545728))) (.spC (.spT (.lf 33821580 45335329) (.lf 38311170 51471102)) (.spT (.lf 33805066 45263499) (.lf 38292464 51396276)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p4 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33790678 45180340) (.lf 38276166 51310507)) (.spT (.lf 33774178 45108575) (.lf 38257476 51235749))) (.spC (.spT (.lf 33774186 45033870) (.lf 38257486 51161045)) (.spT (.lf 33757695 44962140) (.lf 38238805 51086324)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p5 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33608325 44887455) (.lf 38238805 51011639)) (.spT (.lf 33591923 44815795) (.lf 38220143 50936990))) (.spC (.spT (.lf 33591923 44741146) (.lf 38220143 50862341)) (.spT (.lf 33591923 44685160) (.lf 38220143 50806355)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p6 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33575488 44613114) (.lf 38201444 50731314)) (.spT (.lf 33575488 44557155) (.lf 38201444 50675355))) (.spC (.spT (.lf 33559102 44485574) (.lf 38182800 50600788)) (.spT (.lf 33559102 44429642) (.lf 38182800 50544856)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p7 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33559102 44355066) (.lf 38182800 50470280)) (.spT (.lf 33559102 44299134) (.lf 38182800 50414349))) (.spC (.spT (.lf 33559102 44243203) (.lf 38182800 50358417)) (.spT (.lf 33542716 44171613) (.lf 38164156 50283841)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p8 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33542820 44116344) (.lf 38164275 50228591)) (.spT (.lf 33542820 44060439) (.lf 38164275 50172686))) (.spC (.spT (.lf 33542820 44004534) (.lf 38164275 50116781)) (.spT (.lf 33542820 43948630) (.lf 38164275 50060877)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p9 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33542820 43892725) (.lf 38164275 50004972)) (.spT (.lf 33542820 43836820) (.lf 38164275 49949067))) (.spC (.spT (.lf 33542820 43799550) (.lf 38164275 49911797)) (.spT (.lf 33559198 43740661) (.lf 38182910 49855893)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p10 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33559182 43684850) (.lf 38182891 49800079)) (.spT (.lf 33559182 43647562) (.lf 38182891 49762791))) (.spC (.spT (.lf 33559182 43591630) (.lf 38182891 49706859)) (.spT (.lf 33575568 43551356) (.lf 38201535 49669571)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_64_p11 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33500964 43495368) (.lf 38201544 49613584)) (.spT (.lf 33575576 43458062) (.lf 38201544 49576278))) (.spC (.spT (.lf 33500956 43402113) (.lf 38201535 49520328)) (.spT (.lf 33442673 43361800) (.lf 38220198 49483004)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_64 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39104761 54511245) (.lf 39104761 54511245)) (.spC (.lf 38952306 53977652) (.lf 38952306 53977652))) (.spC (.spC (.lf 38800444 53484100) (.lf 38800444 53484100)) (.spC (.lf 38649175 52992477) (.lf 38649175 52992477)))) (.spC (.spC (.spC (.lf 38573979 52615468) (.lf 38536309 52502458)) (.spC (.lf 38461190 52201907) (.spC (.lf 38442410 52126787) (.lf 38442410 52126787)))) (.spC (.spC (.spC (.lf 38386143 51939263) (.lf 38386143 51939263)) (.spC (.lf 38367400 51770574) (.lf 38348666 51714371))) (.spC (.spC (.lf 38348547 51601903) (.spT (.lf 33821516 45409967) (.lf 38311097 51545728))) (.spC (.spT (.lf 33821580 45335329) (.lf 38311170 51471102)) (.spT (.lf 33805066 45263499) (.lf 38292464 51396276))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33790678 45180340) (.lf 38276166 51310507)) (.spT (.lf 33774178 45108575) (.lf 38257476 51235749))) (.spC (.spT (.lf 33774186 45033870) (.lf 38257486 51161045)) (.spT (.lf 33757695 44962140) (.lf 38238805 51086324)))) (.spC (.spC (.spT (.lf 33608325 44887455) (.lf 38238805 51011639)) (.spT (.lf 33591923 44815795) (.lf 38220143 50936990))) (.spC (.spT (.lf 33591923 44741146) (.lf 38220143 50862341)) (.spT (.lf 33591923 44685160) (.lf 38220143 50806355))))) (.spC (.spC (.spC (.spT (.lf 33575488 44613114) (.lf 38201444 50731314)) (.spT (.lf 33575488 44557155) (.lf 38201444 50675355))) (.spC (.spT (.lf 33559102 44485574) (.lf 38182800 50600788)) (.spT (.lf 33559102 44429642) (.lf 38182800 50544856)))) (.spC (.spC (.spT (.lf 33559102 44355066) (.lf 38182800 50470280)) (.spT (.lf 33559102 44299134) (.lf 38182800 50414349))) (.spC (.spT (.lf 33559102 44243203) (.lf 38182800 50358417)) (.spT (.lf 33542716 44171613) (.lf 38164156 50283841)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33542820 44116344) (.lf 38164275 50228591)) (.spT (.lf 33542820 44060439) (.lf 38164275 50172686))) (.spC (.spT (.lf 33542820 44004534) (.lf 38164275 50116781)) (.spT (.lf 33542820 43948630) (.lf 38164275 50060877)))) (.spC (.spC (.spT (.lf 33542820 43892725) (.lf 38164275 50004972)) (.spT (.lf 33542820 43836820) (.lf 38164275 49949067))) (.spC (.spT (.lf 33542820 43799550) (.lf 38164275 49911797)) (.spT (.lf 33559198 43740661) (.lf 38182910 49855893))))) (.spC (.spC (.spC (.spT (.lf 33559182 43684850) (.lf 38182891 49800079)) (.spT (.lf 33559182 43647562) (.lf 38182891 49762791))) (.spC (.spT (.lf 33559182 43591630) (.lf 38182891 49706859)) (.spT (.lf 33575568 43551356) (.lf 38201535 49669571)))) (.spC (.spC (.spT (.lf 33500964 43495368) (.lf 38201544 49613584)) (.spT (.lf 33575576 43458062) (.lf 38201544 49576278))) (.spC (.spT (.lf 33500956 43402113) (.lf 38201535 49520328)) (.spT (.lf 33442673 43361800) (.lf 38220198 49483004)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p2 c4_B7_sub_64_p3))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p4 c4_B7_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p6 c4_B7_sub_64_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p8 c4_B7_sub_64_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B7_sub_64_p10 c4_B7_sub_64_p11))))

private theorem c4_B7_sub_65_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56856907 79477617) (.lf 65712723 91927098)) (.spT (.lf 56801383 79104740) (.lf 65648551 91542063))) (.spC (.spT (.lf 56745967 78796386) (.lf 65584503 91221575)) (.spT (.lf 56690551 78616253) (.lf 65520456 90901339)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56562527 78359574) (.lf 65520393 90644648)) (.spT (.lf 56507290 78051648) (.lf 65456408 90324724))) (.spC (.spT (.lf 56479752 77770041) (.lf 65424510 90037136)) (.spT (.lf 56479752 77514476) (.lf 65424510 89781572)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56452698 77269050) (.lf 65393171 89530270)) (.spT (.lf 56452698 77045538) (.lf 65393171 89306758))) (.spC (.spT (.lf 56425134 76796083) (.lf 65361241 89051316)) (.spT (.lf 56425134 76572572) (.lf 65361241 88827804)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56452698 76375003) (.lf 65393171 88636223)) (.spT (.lf 56324977 76151491) (.lf 65393171 88412711))) (.spC (.spT (.lf 56324977 75959910) (.lf 65393171 88221129)) (.spT (.lf 56379982 75788285) (.lf 65457032 88061478)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p4 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56379553 75596946) (.lf 65456533 87870046)) (.spT (.lf 56407082 75559055) (.lf 65488495 87710240))) (.spC (.spT (.lf 56434665 75393088) (.lf 65520518 87550215)) (.spT (.lf 56489777 75221254) (.lf 65584503 87390253)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p5 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56489777 75061104) (.lf 65584503 87230103)) (.spT (.lf 56544997 74920988) (.lf 65648613 87101883))) (.spC (.spT (.lf 56471871 74780936) (.lf 65712723 86973726)) (.spT (.lf 56527020 74769154) (.lf 65776896 86845381)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p6 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56553572 74507072) (.lf 65807793 86717502)) (.spT (.lf 56608828 74527353) (.lf 65872090 86621057))) (.spC (.spT (.lf 56664137 74418966) (.lf 65936450 86524486)) (.spT (.lf 56747181 74304591) (.lf 66033084 86427852)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_65_p7 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56775134 74201607) (.lf 66065610 86330840)) (.spT (.lf 56858341 74087007) (.lf 66162434 86234017))) (.spC (.spT (.lf 56913881 73978209) (.lf 66227061 86137083)) (.spT (.lf 56997291 73895683) (.lf 66324121 86072377)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_65 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56856907 79477617) (.lf 65712723 91927098)) (.spT (.lf 56801383 79104740) (.lf 65648551 91542063))) (.spC (.spT (.lf 56745967 78796386) (.lf 65584503 91221575)) (.spT (.lf 56690551 78616253) (.lf 65520456 90901339)))) (.spC (.spC (.spT (.lf 56562527 78359574) (.lf 65520393 90644648)) (.spT (.lf 56507290 78051648) (.lf 65456408 90324724))) (.spC (.spT (.lf 56479752 77770041) (.lf 65424510 90037136)) (.spT (.lf 56479752 77514476) (.lf 65424510 89781572))))) (.spC (.spC (.spC (.spT (.lf 56452698 77269050) (.lf 65393171 89530270)) (.spT (.lf 56452698 77045538) (.lf 65393171 89306758))) (.spC (.spT (.lf 56425134 76796083) (.lf 65361241 89051316)) (.spT (.lf 56425134 76572572) (.lf 65361241 88827804)))) (.spC (.spC (.spT (.lf 56452698 76375003) (.lf 65393171 88636223)) (.spT (.lf 56324977 76151491) (.lf 65393171 88412711))) (.spC (.spT (.lf 56324977 75959910) (.lf 65393171 88221129)) (.spT (.lf 56379982 75788285) (.lf 65457032 88061478)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56379553 75596946) (.lf 65456533 87870046)) (.spT (.lf 56407082 75559055) (.lf 65488495 87710240))) (.spC (.spT (.lf 56434665 75393088) (.lf 65520518 87550215)) (.spT (.lf 56489777 75221254) (.lf 65584503 87390253)))) (.spC (.spC (.spT (.lf 56489777 75061104) (.lf 65584503 87230103)) (.spT (.lf 56544997 74920988) (.lf 65648613 87101883))) (.spC (.spT (.lf 56471871 74780936) (.lf 65712723 86973726)) (.spT (.lf 56527020 74769154) (.lf 65776896 86845381))))) (.spC (.spC (.spC (.spT (.lf 56553572 74507072) (.lf 65807793 86717502)) (.spT (.lf 56608828 74527353) (.lf 65872090 86621057))) (.spC (.spT (.lf 56664137 74418966) (.lf 65936450 86524486)) (.spT (.lf 56747181 74304591) (.lf 66033084 86427852)))) (.spC (.spC (.spT (.lf 56775134 74201607) (.lf 66065610 86330840)) (.spT (.lf 56858341 74087007) (.lf 66162434 86234017))) (.spC (.spT (.lf 56913881 73978209) (.lf 66227061 86137083)) (.spT (.lf 56997291 73895683) (.lf 66324121 86072377))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B7_sub_65_p0 c4_B7_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B7_sub_65_p2 c4_B7_sub_65_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B7_sub_65_p4 c4_B7_sub_65_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B7_sub_65_p6 c4_B7_sub_65_p7)))

private theorem c4_B7_sub_66_p0 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100941739 141268959) (.lf 118537088 166272876)) (.spT (.lf 100941739 140806376) (.lf 118537088 165347257))) (.spC (.spT (.lf 100941739 139996035) (.lf 118537088 164536917)) (.spT (.lf 101040363 138755770) (.lf 118652904 163784117)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_66_p1 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101139012 138962791) (.lf 118768748 163087693)) (.spT (.lf 101287310 137882305) (.lf 118942896 162507201))) (.spC (.spT (.lf 101435607 137730605) (.lf 119117043 161926255)) (.spT (.lf 101633917 137217546) (.lf 119349921 161460499)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_66_p2 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101828571 136703156) (.lf 119578505 160992540)) (.spT (.lf 101659006 136280843) (.lf 119929518 160641527))) (.spC (.spT (.lf 101857851 135880691) (.lf 120164100 160289024)) (.spT (.lf 102156846 135515098) (.lf 120516832 159995080)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_66_p3 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102976002 135195802) (.lf 120925947 159758885)) (.spT (.lf 102854503 135408309) (.lf 121339874 159581487))) (.spC (.spT (.lf 103156623 135158921) (.lf 121696292 159403104)) (.spT (.lf 103936203 135385911) (.lf 122053522 159224490)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_66 :
    evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 100941739 141268959) (.lf 118537088 166272876)) (.spT (.lf 100941739 140806376) (.lf 118537088 165347257))) (.spC (.spT (.lf 100941739 139996035) (.lf 118537088 164536917)) (.spT (.lf 101040363 138755770) (.lf 118652904 163784117)))) (.spC (.spC (.spT (.lf 101139012 138962791) (.lf 118768748 163087693)) (.spT (.lf 101287310 137882305) (.lf 118942896 162507201))) (.spC (.spT (.lf 101435607 137730605) (.lf 119117043 161926255)) (.spT (.lf 101633917 137217546) (.lf 119349921 161460499))))) (.spC (.spC (.spC (.spT (.lf 101828571 136703156) (.lf 119578505 160992540)) (.spT (.lf 101659006 136280843) (.lf 119929518 160641527))) (.spC (.spT (.lf 101857851 135880691) (.lf 120164100 160289024)) (.spT (.lf 102156846 135515098) (.lf 120516832 159995080)))) (.spC (.spC (.spT (.lf 102976002 135195802) (.lf 120925947 159758885)) (.spT (.lf 102854503 135408309) (.lf 121339874 159581487))) (.spC (.spT (.lf 103156623 135158921) (.lf 121696292 159403104)) (.spT (.lf 103936203 135385911) (.lf 122053522 159224490)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B7_sub_66_p0 c4_B7_sub_66_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B7_sub_66_p2 c4_B7_sub_66_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39104761 54511245) (.lf 39104761 54511245)) (.spC (.lf 38952306 53977652) (.lf 38952306 53977652))) (.spC (.spC (.lf 38800444 53484100) (.lf 38800444 53484100)) (.spC (.lf 38649175 52992477) (.lf 38649175 52992477)))) (.spC (.spC (.spC (.lf 38573979 52615468) (.lf 38536309 52502458)) (.spC (.lf 38461190 52201907) (.spC (.lf 38442410 52126787) (.lf 38442410 52126787)))) (.spC (.spC (.spC (.lf 38386143 51939263) (.lf 38386143 51939263)) (.spC (.lf 38367400 51770574) (.lf 38348666 51714371))) (.spC (.spC (.lf 38348547 51601903) (.spT (.lf 33821516 45409967) (.lf 38311097 51545728))) (.spC (.spT (.lf 33821580 45335329) (.lf 38311170 51471102)) (.spT (.lf 33805066 45263499) (.lf 38292464 51396276))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33790678 45180340) (.lf 38276166 51310507)) (.spT (.lf 33774178 45108575) (.lf 38257476 51235749))) (.spC (.spT (.lf 33774186 45033870) (.lf 38257486 51161045)) (.spT (.lf 33757695 44962140) (.lf 38238805 51086324)))) (.spC (.spC (.spT (.lf 33608325 44887455) (.lf 38238805 51011639)) (.spT (.lf 33591923 44815795) (.lf 38220143 50936990))) (.spC (.spT (.lf 33591923 44741146) (.lf 38220143 50862341)) (.spT (.lf 33591923 44685160) (.lf 38220143 50806355))))) (.spC (.spC (.spC (.spT (.lf 33575488 44613114) (.lf 38201444 50731314)) (.spT (.lf 33575488 44557155) (.lf 38201444 50675355))) (.spC (.spT (.lf 33559102 44485574) (.lf 38182800 50600788)) (.spT (.lf 33559102 44429642) (.lf 38182800 50544856)))) (.spC (.spC (.spT (.lf 33559102 44355066) (.lf 38182800 50470280)) (.spT (.lf 33559102 44299134) (.lf 38182800 50414349))) (.spC (.spT (.lf 33559102 44243203) (.lf 38182800 50358417)) (.spT (.lf 33542716 44171613) (.lf 38164156 50283841)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33542820 44116344) (.lf 38164275 50228591)) (.spT (.lf 33542820 44060439) (.lf 38164275 50172686))) (.spC (.spT (.lf 33542820 44004534) (.lf 38164275 50116781)) (.spT (.lf 33542820 43948630) (.lf 38164275 50060877)))) (.spC (.spC (.spT (.lf 33542820 43892725) (.lf 38164275 50004972)) (.spT (.lf 33542820 43836820) (.lf 38164275 49949067))) (.spC (.spT (.lf 33542820 43799550) (.lf 38164275 49911797)) (.spT (.lf 33559198 43740661) (.lf 38182910 49855893))))) (.spC (.spC (.spC (.spT (.lf 33559182 43684850) (.lf 38182891 49800079)) (.spT (.lf 33559182 43647562) (.lf 38182891 49762791))) (.spC (.spT (.lf 33559182 43591630) (.lf 38182891 49706859)) (.spT (.lf 33575568 43551356) (.lf 38201535 49669571)))) (.spC (.spC (.spT (.lf 33500964 43495368) (.lf 38201544 49613584)) (.spT (.lf 33575576 43458062) (.lf 38201544 49576278))) (.spC (.spT (.lf 33500956 43402113) (.lf 38201535 49520328)) (.spT (.lf 33442673 43361800) (.lf 38220198 49483004)))))))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56856907 79477617) (.lf 65712723 91927098)) (.spT (.lf 56801383 79104740) (.lf 65648551 91542063))) (.spC (.spT (.lf 56745967 78796386) (.lf 65584503 91221575)) (.spT (.lf 56690551 78616253) (.lf 65520456 90901339)))) (.spC (.spC (.spT (.lf 56562527 78359574) (.lf 65520393 90644648)) (.spT (.lf 56507290 78051648) (.lf 65456408 90324724))) (.spC (.spT (.lf 56479752 77770041) (.lf 65424510 90037136)) (.spT (.lf 56479752 77514476) (.lf 65424510 89781572))))) (.spC (.spC (.spC (.spT (.lf 56452698 77269050) (.lf 65393171 89530270)) (.spT (.lf 56452698 77045538) (.lf 65393171 89306758))) (.spC (.spT (.lf 56425134 76796083) (.lf 65361241 89051316)) (.spT (.lf 56425134 76572572) (.lf 65361241 88827804)))) (.spC (.spC (.spT (.lf 56452698 76375003) (.lf 65393171 88636223)) (.spT (.lf 56324977 76151491) (.lf 65393171 88412711))) (.spC (.spT (.lf 56324977 75959910) (.lf 65393171 88221129)) (.spT (.lf 56379982 75788285) (.lf 65457032 88061478)))))) (.spC (.spC (.spC (.spC (.spT (.lf 56379553 75596946) (.lf 65456533 87870046)) (.spT (.lf 56407082 75559055) (.lf 65488495 87710240))) (.spC (.spT (.lf 56434665 75393088) (.lf 65520518 87550215)) (.spT (.lf 56489777 75221254) (.lf 65584503 87390253)))) (.spC (.spC (.spT (.lf 56489777 75061104) (.lf 65584503 87230103)) (.spT (.lf 56544997 74920988) (.lf 65648613 87101883))) (.spC (.spT (.lf 56471871 74780936) (.lf 65712723 86973726)) (.spT (.lf 56527020 74769154) (.lf 65776896 86845381))))) (.spC (.spC (.spC (.spT (.lf 56553572 74507072) (.lf 65807793 86717502)) (.spT (.lf 56608828 74527353) (.lf 65872090 86621057))) (.spC (.spT (.lf 56664137 74418966) (.lf 65936450 86524486)) (.spT (.lf 56747181 74304591) (.lf 66033084 86427852)))) (.spC (.spC (.spT (.lf 56775134 74201607) (.lf 66065610 86330840)) (.spT (.lf 56858341 74087007) (.lf 66162434 86234017))) (.spC (.spT (.lf 56913881 73978209) (.lf 66227061 86137083)) (.spT (.lf 56997291 73895683) (.lf 66324121 86072377))))))) = true) ∧
    (evalC4Tree fn4_B7_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 100941739 141268959) (.lf 118537088 166272876)) (.spT (.lf 100941739 140806376) (.lf 118537088 165347257))) (.spC (.spT (.lf 100941739 139996035) (.lf 118537088 164536917)) (.spT (.lf 101040363 138755770) (.lf 118652904 163784117)))) (.spC (.spC (.spT (.lf 101139012 138962791) (.lf 118768748 163087693)) (.spT (.lf 101287310 137882305) (.lf 118942896 162507201))) (.spC (.spT (.lf 101435607 137730605) (.lf 119117043 161926255)) (.spT (.lf 101633917 137217546) (.lf 119349921 161460499))))) (.spC (.spC (.spC (.spT (.lf 101828571 136703156) (.lf 119578505 160992540)) (.spT (.lf 101659006 136280843) (.lf 119929518 160641527))) (.spC (.spT (.lf 101857851 135880691) (.lf 120164100 160289024)) (.spT (.lf 102156846 135515098) (.lf 120516832 159995080)))) (.spC (.spC (.spT (.lf 102976002 135195802) (.lf 120925947 159758885)) (.spT (.lf 102854503 135408309) (.lf 121339874 159581487))) (.spC (.spT (.lf 103156623 135158921) (.lf 121696292 159403104)) (.spT (.lf 103936203 135385911) (.lf 122053522 159224490)))))) = true) :=
  ⟨c4_B7_sub_64, c4_B7_sub_65, c4_B7_sub_66⟩
