-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:28.879383+00:00
-- url     : https://prove2.me/submissions/2e9808ad-b719-4668-817e-bea064f0f826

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

private theorem c4_B1b_sub_22_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31917169 31917169) (.lf 34292558 38340816)) (.spT (.lf 31849105 31849105) (.lf 34242374 38273903))) (.spC (.spT (.lf 31782799 31782799) (.lf 34175559 38207089)) (.spT (.lf 31718197 31718197) (.lf 34125522 38140372)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31655243 31655243) (.lf 34075590 38073736)) (.spT (.lf 31593888 31593888) (.lf 34025723 38007248))) (.spC (.spT (.lf 31534083 31534083) (.lf 33975856 37940791)) (.spT (.lf 31475780 31475780) (.lf 33926135 37891070)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31418934 31418934) (.lf 33876500 37825046)) (.spT (.lf 31363502 31363502) (.lf 33843433 37775447))) (.spC (.spT (.lf 31309443 31309443) (.lf 33793914 37709403)) (.spT (.lf 31256715 31256715) (.lf 33744436 37659924)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31205280 31205280) (.lf 33711578 37610654)) (.spT (.lf 31155102 31155102) (.lf 33662244 37544875))) (.spC (.spT (.lf 31106144 31106144) (.lf 33629387 37495573)) (.spT (.lf 31058371 31058371) (.lf 33596562 37446336)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31011752 31011752) (.lf 33549427 37399161)) (.spT (.lf 30966253 30966253) (.lf 33516680 37350041))) (.spC (.spT (.lf 30921844 30921844) (.lf 33483933 37317278)) (.spT (.lf 30878495 30878495) (.lf 33451249 37268253)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30836178 30836178) (.lf 33418518 37219220)) (.spT (.lf 30794864 30794864) (.lf 33385899 37186600))) (.spC (.spT (.lf 30754527 30754527) (.lf 33353343 37137759)) (.spT (.lf 30715141 30715141) (.lf 33320787 37105203)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30676682 30676682) (.lf 33288334 37056416)) (.spT (.lf 30639125 30639125) (.lf 33272080 37023908))) (.spC (.spT (.lf 30602446 30602446) (.lf 33239603 36991431)) (.spT (.lf 30566624 30566624) (.lf 33207159 36942764)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_22_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30531637 30531637) (.lf 33191008 36910406)) (.spT (.lf 30497463 30497463) (.lf 33158610 36878009))) (.spC (.spT (.lf 30464083 30464083) (.lf 33142412 36845620)) (.spT (.lf 30431476 30431476) (.lf 33110062 36813270)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_22 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31917169 31917169) (.lf 34292558 38340816)) (.spT (.lf 31849105 31849105) (.lf 34242374 38273903))) (.spC (.spT (.lf 31782799 31782799) (.lf 34175559 38207089)) (.spT (.lf 31718197 31718197) (.lf 34125522 38140372)))) (.spC (.spC (.spT (.lf 31655243 31655243) (.lf 34075590 38073736)) (.spT (.lf 31593888 31593888) (.lf 34025723 38007248))) (.spC (.spT (.lf 31534083 31534083) (.lf 33975856 37940791)) (.spT (.lf 31475780 31475780) (.lf 33926135 37891070))))) (.spC (.spC (.spC (.spT (.lf 31418934 31418934) (.lf 33876500 37825046)) (.spT (.lf 31363502 31363502) (.lf 33843433 37775447))) (.spC (.spT (.lf 31309443 31309443) (.lf 33793914 37709403)) (.spT (.lf 31256715 31256715) (.lf 33744436 37659924)))) (.spC (.spC (.spT (.lf 31205280 31205280) (.lf 33711578 37610654)) (.spT (.lf 31155102 31155102) (.lf 33662244 37544875))) (.spC (.spT (.lf 31106144 31106144) (.lf 33629387 37495573)) (.spT (.lf 31058371 31058371) (.lf 33596562 37446336)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31011752 31011752) (.lf 33549427 37399161)) (.spT (.lf 30966253 30966253) (.lf 33516680 37350041))) (.spC (.spT (.lf 30921844 30921844) (.lf 33483933 37317278)) (.spT (.lf 30878495 30878495) (.lf 33451249 37268253)))) (.spC (.spC (.spT (.lf 30836178 30836178) (.lf 33418518 37219220)) (.spT (.lf 30794864 30794864) (.lf 33385899 37186600))) (.spC (.spT (.lf 30754527 30754527) (.lf 33353343 37137759)) (.spT (.lf 30715141 30715141) (.lf 33320787 37105203))))) (.spC (.spC (.spC (.spT (.lf 30676682 30676682) (.lf 33288334 37056416)) (.spT (.lf 30639125 30639125) (.lf 33272080 37023908))) (.spC (.spT (.lf 30602446 30602446) (.lf 33239603 36991431)) (.spT (.lf 30566624 30566624) (.lf 33207159 36942764)))) (.spC (.spC (.spT (.lf 30531637 30531637) (.lf 33191008 36910406)) (.spT (.lf 30497463 30497463) (.lf 33158610 36878009))) (.spC (.spT (.lf 30464083 30464083) (.lf 33142412 36845620)) (.spT (.lf 30431476 30431476) (.lf 33110062 36813270))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B1b_sub_22_p0 c4_B1b_sub_22_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B1b_sub_22_p2 c4_B1b_sub_22_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B1b_sub_22_p4 c4_B1b_sub_22_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B1b_sub_22_p6 c4_B1b_sub_22_p7)))

private theorem c4_B1b_sub_23_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56765458 56765458) (.lf 61170184 69412289)) (.spT (.lf 56471629 56471629) (.lf 60931703 69114188))) (.spC (.spT (.lf 56200600 56200600) (.lf 60723643 68846450)) (.spT (.lf 55950308 55950308) (.lf 60546002 68579988)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55718928 55718928) (.lf 60341164 68345886)) (.spT (.lf 55504841 55504841) (.lf 60193990 68110409))) (.spC (.spT (.lf 55306601 55306601) (.lf 60047103 67904739)) (.spT (.lf 55122915 55122915) (.lf 59900647 67699700)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54952625 54952625) (.lf 59786056 67527118)) (.spT (.lf 54794690 54794690) (.lf 59640308 67352220))) (.spC (.spT (.lf 54648170 54648170) (.lf 59553114 67206841)) (.spT (.lf 54512216 54512216) (.lf 59465921 67061518)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54386059 54386059) (.lf 59349677 66916195)) (.spT (.lf 54268999 54268999) (.lf 59291747 66800335))) (.spC (.spT (.lf 54160402 54160402) (.lf 59204964 66684587)) (.spT (.lf 54059687 54059687) (.lf 59147147 66597861)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53966324 53966324) (.lf 59064686 66488764)) (.spT (.lf 53879830 53879830) (.lf 59035846 66402243))) (.spC (.spT (.lf 53799758 53799758) (.lf 59007048 66344619)) (.spT (.lf 53725700 53725700) (.lf 58949452 66258225)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53657280 53657280) (.lf 58920682 66200643)) (.spT (.lf 53594152 53594152) (.lf 58891926 66143131))) (.spC (.spT (.lf 53535995 53535995) (.lf 58863170 66085606)) (.spT (.lf 53482515 53482515) (.lf 58834428 66028122)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53433436 53433436) (.lf 58805995 65971353)) (.spT (.lf 53388506 53388506) (.lf 58805995 65942639))) (.spC (.spT (.lf 53347489 53347489) (.lf 58805980 65913911)) (.spT (.lf 53310165 53310165) (.lf 58777281 65856512)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_23_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53276332 53276332) (.lf 58777295 65827826)) (.spT (.lf 53245799 53245799) (.lf 58777295 65827826))) (.spC (.spT (.lf 53218389 53218389) (.lf 58777295 65799126)) (.spT (.lf 53193937 53193937) (.lf 58777295 65770426)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_23 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56765458 56765458) (.lf 61170184 69412289)) (.spT (.lf 56471629 56471629) (.lf 60931703 69114188))) (.spC (.spT (.lf 56200600 56200600) (.lf 60723643 68846450)) (.spT (.lf 55950308 55950308) (.lf 60546002 68579988)))) (.spC (.spC (.spT (.lf 55718928 55718928) (.lf 60341164 68345886)) (.spT (.lf 55504841 55504841) (.lf 60193990 68110409))) (.spC (.spT (.lf 55306601 55306601) (.lf 60047103 67904739)) (.spT (.lf 55122915 55122915) (.lf 59900647 67699700))))) (.spC (.spC (.spC (.spT (.lf 54952625 54952625) (.lf 59786056 67527118)) (.spT (.lf 54794690 54794690) (.lf 59640308 67352220))) (.spC (.spT (.lf 54648170 54648170) (.lf 59553114 67206841)) (.spT (.lf 54512216 54512216) (.lf 59465921 67061518)))) (.spC (.spC (.spT (.lf 54386059 54386059) (.lf 59349677 66916195)) (.spT (.lf 54268999 54268999) (.lf 59291747 66800335))) (.spC (.spT (.lf 54160402 54160402) (.lf 59204964 66684587)) (.spT (.lf 54059687 54059687) (.lf 59147147 66597861)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53966324 53966324) (.lf 59064686 66488764)) (.spT (.lf 53879830 53879830) (.lf 59035846 66402243))) (.spC (.spT (.lf 53799758 53799758) (.lf 59007048 66344619)) (.spT (.lf 53725700 53725700) (.lf 58949452 66258225)))) (.spC (.spC (.spT (.lf 53657280 53657280) (.lf 58920682 66200643)) (.spT (.lf 53594152 53594152) (.lf 58891926 66143131))) (.spC (.spT (.lf 53535995 53535995) (.lf 58863170 66085606)) (.spT (.lf 53482515 53482515) (.lf 58834428 66028122))))) (.spC (.spC (.spC (.spT (.lf 53433436 53433436) (.lf 58805995 65971353)) (.spT (.lf 53388506 53388506) (.lf 58805995 65942639))) (.spC (.spT (.lf 53347489 53347489) (.lf 58805980 65913911)) (.spT (.lf 53310165 53310165) (.lf 58777281 65856512)))) (.spC (.spC (.spT (.lf 53276332 53276332) (.lf 58777295 65827826)) (.spT (.lf 53245799 53245799) (.lf 58777295 65827826))) (.spC (.spT (.lf 53218389 53218389) (.lf 58777295 65799126)) (.spT (.lf 53193937 53193937) (.lf 58777295 65770426))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B1b_sub_23_p0 c4_B1b_sub_23_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B1b_sub_23_p2 c4_B1b_sub_23_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B1b_sub_23_p4 c4_B1b_sub_23_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B1b_sub_23_p6 c4_B1b_sub_23_p7)))

private theorem c4_B1b_sub_24_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99287796 99287796) (.lf 108367237 124631190)) (.spT (.lf 98943222 98943222) (.lf 108208650 124261155))) (.spC (.spT (.lf 98677203 98677203) (.lf 108103029 123944395)) (.spT (.lf 98476188 98476188) (.lf 108050270 123733360)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_24_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98329438 98329438) (.lf 108050348 123628099)) (.spT (.lf 98228342 98228342) (.lf 108050348 123522581))) (.spC (.spT (.lf 98165921 98165921) (.lf 108155917 123469771)) (.spT (.lf 98136467 98136467) (.lf 108208728 123469771)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_24_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98135270 98135270) (.lf 108312160 123467811)) (.spT (.lf 98158414 98158414) (.lf 108470898 123520723))) (.spC (.spT (.lf 98202618 98202618) (.lf 108630102 123573791)) (.spT (.lf 98265120 98265120) (.lf 108789306 123679927)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_24_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98343575 98343575) (.lf 108948718 123785986)) (.spT (.lf 98435985 98435985) (.lf 109161717 123892485))) (.spC (.spT (.lf 98540637 98540637) (.lf 109375080 124052442)) (.spT (.lf 98656059 98656059) (.lf 109535375 124212738)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_24 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 99287796 99287796) (.lf 108367237 124631190)) (.spT (.lf 98943222 98943222) (.lf 108208650 124261155))) (.spC (.spT (.lf 98677203 98677203) (.lf 108103029 123944395)) (.spT (.lf 98476188 98476188) (.lf 108050270 123733360)))) (.spC (.spC (.spT (.lf 98329438 98329438) (.lf 108050348 123628099)) (.spT (.lf 98228342 98228342) (.lf 108050348 123522581))) (.spC (.spT (.lf 98165921 98165921) (.lf 108155917 123469771)) (.spT (.lf 98136467 98136467) (.lf 108208728 123469771))))) (.spC (.spC (.spC (.spT (.lf 98135270 98135270) (.lf 108312160 123467811)) (.spT (.lf 98158414 98158414) (.lf 108470898 123520723))) (.spC (.spT (.lf 98202618 98202618) (.lf 108630102 123573791)) (.spT (.lf 98265120 98265120) (.lf 108789306 123679927)))) (.spC (.spC (.spT (.lf 98343575 98343575) (.lf 108948718 123785986)) (.spT (.lf 98435985 98435985) (.lf 109161717 123892485))) (.spC (.spT (.lf 98540637 98540637) (.lf 109375080 124052442)) (.spT (.lf 98656059 98656059) (.lf 109535375 124212738)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B1b_sub_24_p0 c4_B1b_sub_24_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B1b_sub_24_p2 c4_B1b_sub_24_p3))

private theorem c4_B1b_sub_25_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 170718959 199884116) (.lf 170718959 199884116)) (.lf 201401168 237646835)) (.spT (.spC (.lf 171076298 199618472) (.lf 171076298 199618472)) (.lf 202288832 237942723))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_25_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 171828470 199942732) (.lf 171828470 199942732)) (.lf 203178237 238435483)) (.spT (.spC (.lf 172271166 200151448) (.lf 172271166 200151448)) (.lf 204173233 239231480))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_25_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 173278699 200713514) (.lf 173278699 200713514)) (.lf 205367346 240022108)) (.spT (.spC (.lf 174296987 201488230) (.lf 174296987 201488230)) (.lf 206574206 241027824))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_25_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 175321276 202267512) (.lf 207788180 242039469)) (.spT (.lf 175943347 203153118) (.lf 209009266 243158798))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_25 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 170718959 199884116) (.lf 170718959 199884116)) (.lf 201401168 237646835)) (.spT (.spC (.lf 171076298 199618472) (.lf 171076298 199618472)) (.lf 202288832 237942723))) (.spC (.spT (.spC (.lf 171828470 199942732) (.lf 171828470 199942732)) (.lf 203178237 238435483)) (.spT (.spC (.lf 172271166 200151448) (.lf 172271166 200151448)) (.lf 204173233 239231480)))) (.spC (.spC (.spT (.spC (.lf 173278699 200713514) (.lf 173278699 200713514)) (.lf 205367346 240022108)) (.spT (.spC (.lf 174296987 201488230) (.lf 174296987 201488230)) (.lf 206574206 241027824))) (.spC (.spT (.lf 175321276 202267512) (.lf 207788180 242039469)) (.spT (.lf 175943347 203153118) (.lf 209009266 243158798))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B1b_sub_25_p0 c4_B1b_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B1b_sub_25_p2 c4_B1b_sub_25_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 31917169 31917169) (.lf 34292558 38340816)) (.spT (.lf 31849105 31849105) (.lf 34242374 38273903))) (.spC (.spT (.lf 31782799 31782799) (.lf 34175559 38207089)) (.spT (.lf 31718197 31718197) (.lf 34125522 38140372)))) (.spC (.spC (.spT (.lf 31655243 31655243) (.lf 34075590 38073736)) (.spT (.lf 31593888 31593888) (.lf 34025723 38007248))) (.spC (.spT (.lf 31534083 31534083) (.lf 33975856 37940791)) (.spT (.lf 31475780 31475780) (.lf 33926135 37891070))))) (.spC (.spC (.spC (.spT (.lf 31418934 31418934) (.lf 33876500 37825046)) (.spT (.lf 31363502 31363502) (.lf 33843433 37775447))) (.spC (.spT (.lf 31309443 31309443) (.lf 33793914 37709403)) (.spT (.lf 31256715 31256715) (.lf 33744436 37659924)))) (.spC (.spC (.spT (.lf 31205280 31205280) (.lf 33711578 37610654)) (.spT (.lf 31155102 31155102) (.lf 33662244 37544875))) (.spC (.spT (.lf 31106144 31106144) (.lf 33629387 37495573)) (.spT (.lf 31058371 31058371) (.lf 33596562 37446336)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31011752 31011752) (.lf 33549427 37399161)) (.spT (.lf 30966253 30966253) (.lf 33516680 37350041))) (.spC (.spT (.lf 30921844 30921844) (.lf 33483933 37317278)) (.spT (.lf 30878495 30878495) (.lf 33451249 37268253)))) (.spC (.spC (.spT (.lf 30836178 30836178) (.lf 33418518 37219220)) (.spT (.lf 30794864 30794864) (.lf 33385899 37186600))) (.spC (.spT (.lf 30754527 30754527) (.lf 33353343 37137759)) (.spT (.lf 30715141 30715141) (.lf 33320787 37105203))))) (.spC (.spC (.spC (.spT (.lf 30676682 30676682) (.lf 33288334 37056416)) (.spT (.lf 30639125 30639125) (.lf 33272080 37023908))) (.spC (.spT (.lf 30602446 30602446) (.lf 33239603 36991431)) (.spT (.lf 30566624 30566624) (.lf 33207159 36942764)))) (.spC (.spC (.spT (.lf 30531637 30531637) (.lf 33191008 36910406)) (.spT (.lf 30497463 30497463) (.lf 33158610 36878009))) (.spC (.spT (.lf 30464083 30464083) (.lf 33142412 36845620)) (.spT (.lf 30431476 30431476) (.lf 33110062 36813270))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56765458 56765458) (.lf 61170184 69412289)) (.spT (.lf 56471629 56471629) (.lf 60931703 69114188))) (.spC (.spT (.lf 56200600 56200600) (.lf 60723643 68846450)) (.spT (.lf 55950308 55950308) (.lf 60546002 68579988)))) (.spC (.spC (.spT (.lf 55718928 55718928) (.lf 60341164 68345886)) (.spT (.lf 55504841 55504841) (.lf 60193990 68110409))) (.spC (.spT (.lf 55306601 55306601) (.lf 60047103 67904739)) (.spT (.lf 55122915 55122915) (.lf 59900647 67699700))))) (.spC (.spC (.spC (.spT (.lf 54952625 54952625) (.lf 59786056 67527118)) (.spT (.lf 54794690 54794690) (.lf 59640308 67352220))) (.spC (.spT (.lf 54648170 54648170) (.lf 59553114 67206841)) (.spT (.lf 54512216 54512216) (.lf 59465921 67061518)))) (.spC (.spC (.spT (.lf 54386059 54386059) (.lf 59349677 66916195)) (.spT (.lf 54268999 54268999) (.lf 59291747 66800335))) (.spC (.spT (.lf 54160402 54160402) (.lf 59204964 66684587)) (.spT (.lf 54059687 54059687) (.lf 59147147 66597861)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53966324 53966324) (.lf 59064686 66488764)) (.spT (.lf 53879830 53879830) (.lf 59035846 66402243))) (.spC (.spT (.lf 53799758 53799758) (.lf 59007048 66344619)) (.spT (.lf 53725700 53725700) (.lf 58949452 66258225)))) (.spC (.spC (.spT (.lf 53657280 53657280) (.lf 58920682 66200643)) (.spT (.lf 53594152 53594152) (.lf 58891926 66143131))) (.spC (.spT (.lf 53535995 53535995) (.lf 58863170 66085606)) (.spT (.lf 53482515 53482515) (.lf 58834428 66028122))))) (.spC (.spC (.spC (.spT (.lf 53433436 53433436) (.lf 58805995 65971353)) (.spT (.lf 53388506 53388506) (.lf 58805995 65942639))) (.spC (.spT (.lf 53347489 53347489) (.lf 58805980 65913911)) (.spT (.lf 53310165 53310165) (.lf 58777281 65856512)))) (.spC (.spC (.spT (.lf 53276332 53276332) (.lf 58777295 65827826)) (.spT (.lf 53245799 53245799) (.lf 58777295 65827826))) (.spC (.spT (.lf 53218389 53218389) (.lf 58777295 65799126)) (.spT (.lf 53193937 53193937) (.lf 58777295 65770426))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 99287796 99287796) (.lf 108367237 124631190)) (.spT (.lf 98943222 98943222) (.lf 108208650 124261155))) (.spC (.spT (.lf 98677203 98677203) (.lf 108103029 123944395)) (.spT (.lf 98476188 98476188) (.lf 108050270 123733360)))) (.spC (.spC (.spT (.lf 98329438 98329438) (.lf 108050348 123628099)) (.spT (.lf 98228342 98228342) (.lf 108050348 123522581))) (.spC (.spT (.lf 98165921 98165921) (.lf 108155917 123469771)) (.spT (.lf 98136467 98136467) (.lf 108208728 123469771))))) (.spC (.spC (.spC (.spT (.lf 98135270 98135270) (.lf 108312160 123467811)) (.spT (.lf 98158414 98158414) (.lf 108470898 123520723))) (.spC (.spT (.lf 98202618 98202618) (.lf 108630102 123573791)) (.spT (.lf 98265120 98265120) (.lf 108789306 123679927)))) (.spC (.spC (.spT (.lf 98343575 98343575) (.lf 108948718 123785986)) (.spT (.lf 98435985 98435985) (.lf 109161717 123892485))) (.spC (.spT (.lf 98540637 98540637) (.lf 109375080 124052442)) (.spT (.lf 98656059 98656059) (.lf 109535375 124212738)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 170718959 199884116) (.lf 170718959 199884116)) (.lf 201401168 237646835)) (.spT (.spC (.lf 171076298 199618472) (.lf 171076298 199618472)) (.lf 202288832 237942723))) (.spC (.spT (.spC (.lf 171828470 199942732) (.lf 171828470 199942732)) (.lf 203178237 238435483)) (.spT (.spC (.lf 172271166 200151448) (.lf 172271166 200151448)) (.lf 204173233 239231480)))) (.spC (.spC (.spT (.spC (.lf 173278699 200713514) (.lf 173278699 200713514)) (.lf 205367346 240022108)) (.spT (.spC (.lf 174296987 201488230) (.lf 174296987 201488230)) (.lf 206574206 241027824))) (.spC (.spT (.lf 175321276 202267512) (.lf 207788180 242039469)) (.spT (.lf 175943347 203153118) (.lf 209009266 243158798))))) = true) :=
  ⟨c4_B1b_sub_22, c4_B1b_sub_23, c4_B1b_sub_24, c4_B1b_sub_25⟩
