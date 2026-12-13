-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:49.697181+00:00
-- url     : https://prove2.me/submissions/f1d9bdc9-6a96-4fd0-a424-949966f7cee0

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_40_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 53871672 105323290) (.lf 53871672 105323290)) (.spC (.lf 54399826 104372613) (.lf 54399826 104372613))) (.spC (.spC (.lf 54936330 103674949) (.lf 54936330 103674949)) (.spC (.lf 55474921 103244076) (.lf 55474921 103244076)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_40_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 56122322 102962761) (.lf 56122322 102962761)) (.spC (.lf 56839012 102797371) (.spC (.lf 57005532 102797371) (.lf 57005532 102797371)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_40_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 57339174 102796717) (.lf 57339174 102796717)) (.spC (.lf 57704213 102768637) (.lf 57704213 102768637))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_40_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 58043684 102796717) (.lf 58043684 102796717)) (.spC (.lf 58299301 102825072) (.spT (.lf 49815517 87314809) (.lf 58498956 102853595)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_40 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 53871672 105323290) (.lf 53871672 105323290)) (.spC (.lf 54399826 104372613) (.lf 54399826 104372613))) (.spC (.spC (.lf 54936330 103674949) (.lf 54936330 103674949)) (.spC (.lf 55474921 103244076) (.lf 55474921 103244076)))) (.spC (.spC (.spC (.lf 56122322 102962761) (.lf 56122322 102962761)) (.spC (.lf 56839012 102797371) (.spC (.lf 57005532 102797371) (.lf 57005532 102797371)))) (.spC (.spC (.spC (.lf 57339174 102796717) (.lf 57339174 102796717)) (.spC (.lf 57704213 102768637) (.lf 57704213 102768637))) (.spC (.spC (.lf 58043684 102796717) (.lf 58043684 102796717)) (.spC (.lf 58299301 102825072) (.spT (.lf 49815517 87314809) (.lf 58498956 102853595))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B11_sub_40_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B11_sub_40_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B11_sub_40_p2 c4_B11_sub_40_p3)))

private theorem c4_B11_sub_41_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 97693783 191933446) (.lf 97693783 191933446)) (.spC (.lf 99328423 191741136) (.lf 99328423 191741136))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_41_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 100989799 191835477) (.lf 100989799 191835477)) (.spC (.lf 102278892 192133094) (.spT (.lf 87060014 162507722) (.lf 103182239 192333838)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_41_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87825394 162532287) (.lf 104089356 192620616)) (.spT (.lf 88514221 162910185) (.lf 104905743 192824713))) (.spC (.spT (.lf 89252201 163020355) (.lf 105780386 193184293)) (.spT (.lf 89995605 163028250) (.lf 106661457 193443432)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_41_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90916315 163364220) (.lf 107503818 193809637)) (.spT (.lf 91462233 163691112) (.lf 108399683 194178523))) (.spC (.spT (.lf 92134793 163892243) (.lf 109196791 194603841)) (.spT (.lf 92902583 164226060) (.lf 110106765 194978536)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_41 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 97693783 191933446) (.lf 97693783 191933446)) (.spC (.lf 99328423 191741136) (.lf 99328423 191741136))) (.spC (.spC (.lf 100989799 191835477) (.lf 100989799 191835477)) (.spC (.lf 102278892 192133094) (.spT (.lf 87060014 162507722) (.lf 103182239 192333838))))) (.spC (.spC (.spC (.spT (.lf 87825394 162532287) (.lf 104089356 192620616)) (.spT (.lf 88514221 162910185) (.lf 104905743 192824713))) (.spC (.spT (.lf 89252201 163020355) (.lf 105780386 193184293)) (.spT (.lf 89995605 163028250) (.lf 106661457 193443432)))) (.spC (.spC (.spT (.lf 90916315 163364220) (.lf 107503818 193809637)) (.spT (.lf 91462233 163691112) (.lf 108399683 194178523))) (.spC (.spT (.lf 92134793 163892243) (.lf 109196791 194603841)) (.spT (.lf 92902583 164226060) (.lf 110106765 194978536)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B11_sub_41_p0 c4_B11_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B11_sub_41_p2 c4_B11_sub_41_p3))

private theorem c4_B11_sub_42_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 155339534 308028373) (.lf 184106115 366280699)) (.spT (.lf 158716481 308952201) (.lf 188108422 367736083))) (.spC (.spT (.lf 162170636 310284300) (.lf 192202235 369596709)) (.spT (.lf 165689131 311660008) (.lf 196372303 371492194)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_42_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 168969265 312427152) (.lf 200259870 373443831)) (.spT (.lf 171962815 314909457) (.lf 203807781 375414892))) (.spC (.spT (.lf 175019311 315838853) (.lf 207430294 377419721)) (.spT (.lf 178298765 318586115) (.lf 211317055 379669951)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_42 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 155339534 308028373) (.lf 184106115 366280699)) (.spT (.lf 158716481 308952201) (.lf 188108422 367736083))) (.spC (.spT (.lf 162170636 310284300) (.lf 192202235 369596709)) (.spT (.lf 165689131 311660008) (.lf 196372303 371492194)))) (.spC (.spC (.spT (.lf 168969265 312427152) (.lf 200259870 373443831)) (.spT (.lf 171962815 314909457) (.lf 203807781 375414892))) (.spC (.spT (.lf 175019311 315838853) (.lf 207430294 377419721)) (.spT (.lf 178298765 318586115) (.lf 211317055 379669951))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B11_sub_42_p0 c4_B11_sub_42_p1)

theorem c4_B11_sub_43 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 301791605 602780922) (.lf 357678940 721541508)) (.spT (.lf 313406744 610788073) (.lf 374916479 730878508))) (.spC (.spT (.lf 328077945 618548743) (.lf 390641646 740624258)) (.spT (.lf 342054135 625647568) (.lf 405397494 749167117)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_44 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 592438018 1207417116) (.lf 592438018 1207417116)) (.lf 702148762 1450152137)) (.spT (.lf 643218419 1240358326) (.lf 762332941 1484543096))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_45 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1157345196 2427014314) (.lf 1157345196 2427014314)) (.lf 1359084267 2894199531)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_47_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15414022 26876266) (.lf 19729949 34429137)) (.spT (.lf 15353929 26751872) (.lf 19653029 34275297))) (.spT (.spC (.lf 15264256 26527939) (.lf 15264256 26527939)) (.lf 19538248 34007424))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15008911 26104387) (.lf 15008911 26104387)) (.lf 19405461 33684645)) (.spT (.spC (.lf 14906611 25834834) (.lf 14906611 25834834)) (.lf 19273194 33363425))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 14805456 25568280) (.spT (.lf 12607771 21823541) (.lf 14805456 25524905))) (.lf 19142408 33045783)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12558522 21710954) (.lf 14747622 25397860)) (.spT (.lf 12509609 21596075) (.lf 14690183 25268621))) (.lf 19011934 32738237)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p4 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12472958 21491666) (.lf 14647143 25153452)) (.spT (.lf 12412173 21366751) (.lf 14575763 25010692))) (.lf 18900805 32450923)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p5 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12369855 21197747) (.lf 14526068 24886007)) (.spT (.lf 12321535 21084484) (.lf 14469326 24758336))) (.lf 18781179 32165662)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p6 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12248377 20969792) (.lf 14383415 24621831)) (.spT (.lf 12188628 20847500) (.lf 14313252 24537635))) (.lf 18578595 31836997)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p7 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12112458 20824431) (.lf 14223804 24380382)) (.spT (.lf 12042037 20721060) (.lf 14141108 24256337))) (.lf 18434014 31656271)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p8 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12005497 20630355) (.lf 14098198 24265047)) (.spT (.lf 11917523 20450372) (.lf 13994890 24058429))) (.lf 18236878 31333729)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p9 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11859627 20380437) (.lf 13926901 23970966)) (.spT (.lf 11790001 20278872) (.lf 13845139 23848322))) (.lf 18041737 31032146)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p10 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11730307 20195903) (.lf 13775039 23747280)) (.spT (.lf 11673363 20119526) (.lf 13708170 23653664))) (.lf 17887080 30853421)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p11 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11605120 20018527) (.lf 13628031 23532003)) (.spT (.lf 11571220 19929267) (.lf 13588222 23432480))) (.lf 17747881 30635922)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p12 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11484461 19785597) (.lf 13548489 23331490)) (.spT (.lf 11445322 19692143) (.lf 13502316 23225952))) (.lf 17644293 30393946)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_47_p13 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11406238 19550842) (.lf 13456207 23125147)) (.spT (.lf 11372854 19456280) (.lf 13416823 23020123))) (.lf 17558307 30153185)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_47 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15414022 26876266) (.lf 19729949 34429137)) (.spT (.lf 15353929 26751872) (.lf 19653029 34275297))) (.spT (.spC (.lf 15264256 26527939) (.lf 15264256 26527939)) (.lf 19538248 34007424))) (.spC (.spT (.spC (.lf 15008911 26104387) (.lf 15008911 26104387)) (.lf 19405461 33684645)) (.spT (.spC (.lf 14906611 25834834) (.lf 14906611 25834834)) (.lf 19273194 33363425)))) (.spC (.spC (.spT (.spC (.lf 14805456 25568280) (.spT (.lf 12607771 21823541) (.lf 14805456 25524905))) (.lf 19142408 33045783)) (.spT (.spC (.spT (.lf 12558522 21710954) (.lf 14747622 25397860)) (.spT (.lf 12509609 21596075) (.lf 14690183 25268621))) (.lf 19011934 32738237))) (.spC (.spT (.spC (.spT (.lf 12472958 21491666) (.lf 14647143 25153452)) (.spT (.lf 12412173 21366751) (.lf 14575763 25010692))) (.lf 18900805 32450923)) (.spT (.spC (.spT (.lf 12369855 21197747) (.lf 14526068 24886007)) (.spT (.lf 12321535 21084484) (.lf 14469326 24758336))) (.lf 18781179 32165662))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12248377 20969792) (.lf 14383415 24621831)) (.spT (.lf 12188628 20847500) (.lf 14313252 24537635))) (.lf 18578595 31836997)) (.spT (.spC (.spT (.lf 12112458 20824431) (.lf 14223804 24380382)) (.spT (.lf 12042037 20721060) (.lf 14141108 24256337))) (.lf 18434014 31656271))) (.spC (.spT (.spC (.spT (.lf 12005497 20630355) (.lf 14098198 24265047)) (.spT (.lf 11917523 20450372) (.lf 13994890 24058429))) (.lf 18236878 31333729)) (.spT (.spC (.spT (.lf 11859627 20380437) (.lf 13926901 23970966)) (.spT (.lf 11790001 20278872) (.lf 13845139 23848322))) (.lf 18041737 31032146)))) (.spC (.spC (.spT (.spC (.spT (.lf 11730307 20195903) (.lf 13775039 23747280)) (.spT (.lf 11673363 20119526) (.lf 13708170 23653664))) (.lf 17887080 30853421)) (.spT (.spC (.spT (.lf 11605120 20018527) (.lf 13628031 23532003)) (.spT (.lf 11571220 19929267) (.lf 13588222 23432480))) (.lf 17747881 30635922))) (.spC (.spT (.spC (.spT (.lf 11484461 19785597) (.lf 13548489 23331490)) (.spT (.lf 11445322 19692143) (.lf 13502316 23225952))) (.lf 17644293 30393946)) (.spT (.spC (.spT (.lf 11406238 19550842) (.lf 13456207 23125147)) (.spT (.lf 11372854 19456280) (.lf 13416823 23020123))) (.lf 17558307 30153185)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p0 c4_B11_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p2 c4_B11_sub_47_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p4 c4_B11_sub_47_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p6 c4_B11_sub_47_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p8 c4_B11_sub_47_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p10 c4_B11_sub_47_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B11_sub_47_p12 c4_B11_sub_47_p13))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 53871672 105323290) (.lf 53871672 105323290)) (.spC (.lf 54399826 104372613) (.lf 54399826 104372613))) (.spC (.spC (.lf 54936330 103674949) (.lf 54936330 103674949)) (.spC (.lf 55474921 103244076) (.lf 55474921 103244076)))) (.spC (.spC (.spC (.lf 56122322 102962761) (.lf 56122322 102962761)) (.spC (.lf 56839012 102797371) (.spC (.lf 57005532 102797371) (.lf 57005532 102797371)))) (.spC (.spC (.spC (.lf 57339174 102796717) (.lf 57339174 102796717)) (.spC (.lf 57704213 102768637) (.lf 57704213 102768637))) (.spC (.spC (.lf 58043684 102796717) (.lf 58043684 102796717)) (.spC (.lf 58299301 102825072) (.spT (.lf 49815517 87314809) (.lf 58498956 102853595))))))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 97693783 191933446) (.lf 97693783 191933446)) (.spC (.lf 99328423 191741136) (.lf 99328423 191741136))) (.spC (.spC (.lf 100989799 191835477) (.lf 100989799 191835477)) (.spC (.lf 102278892 192133094) (.spT (.lf 87060014 162507722) (.lf 103182239 192333838))))) (.spC (.spC (.spC (.spT (.lf 87825394 162532287) (.lf 104089356 192620616)) (.spT (.lf 88514221 162910185) (.lf 104905743 192824713))) (.spC (.spT (.lf 89252201 163020355) (.lf 105780386 193184293)) (.spT (.lf 89995605 163028250) (.lf 106661457 193443432)))) (.spC (.spC (.spT (.lf 90916315 163364220) (.lf 107503818 193809637)) (.spT (.lf 91462233 163691112) (.lf 108399683 194178523))) (.spC (.spT (.lf 92134793 163892243) (.lf 109196791 194603841)) (.spT (.lf 92902583 164226060) (.lf 110106765 194978536)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 155339534 308028373) (.lf 184106115 366280699)) (.spT (.lf 158716481 308952201) (.lf 188108422 367736083))) (.spC (.spT (.lf 162170636 310284300) (.lf 192202235 369596709)) (.spT (.lf 165689131 311660008) (.lf 196372303 371492194)))) (.spC (.spC (.spT (.lf 168969265 312427152) (.lf 200259870 373443831)) (.spT (.lf 171962815 314909457) (.lf 203807781 375414892))) (.spC (.spT (.lf 175019311 315838853) (.lf 207430294 377419721)) (.spT (.lf 178298765 318586115) (.lf 211317055 379669951))))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 301791605 602780922) (.lf 357678940 721541508)) (.spT (.lf 313406744 610788073) (.lf 374916479 730878508))) (.spC (.spT (.lf 328077945 618548743) (.lf 390641646 740624258)) (.spT (.lf 342054135 625647568) (.lf 405397494 749167117)))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 592438018 1207417116) (.lf 592438018 1207417116)) (.lf 702148762 1450152137)) (.spT (.lf 643218419 1240358326) (.lf 762332941 1484543096))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1157345196 2427014314) (.lf 1157345196 2427014314)) (.lf 1359084267 2894199531)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15414022 26876266) (.lf 19729949 34429137)) (.spT (.lf 15353929 26751872) (.lf 19653029 34275297))) (.spT (.spC (.lf 15264256 26527939) (.lf 15264256 26527939)) (.lf 19538248 34007424))) (.spC (.spT (.spC (.lf 15008911 26104387) (.lf 15008911 26104387)) (.lf 19405461 33684645)) (.spT (.spC (.lf 14906611 25834834) (.lf 14906611 25834834)) (.lf 19273194 33363425)))) (.spC (.spC (.spT (.spC (.lf 14805456 25568280) (.spT (.lf 12607771 21823541) (.lf 14805456 25524905))) (.lf 19142408 33045783)) (.spT (.spC (.spT (.lf 12558522 21710954) (.lf 14747622 25397860)) (.spT (.lf 12509609 21596075) (.lf 14690183 25268621))) (.lf 19011934 32738237))) (.spC (.spT (.spC (.spT (.lf 12472958 21491666) (.lf 14647143 25153452)) (.spT (.lf 12412173 21366751) (.lf 14575763 25010692))) (.lf 18900805 32450923)) (.spT (.spC (.spT (.lf 12369855 21197747) (.lf 14526068 24886007)) (.spT (.lf 12321535 21084484) (.lf 14469326 24758336))) (.lf 18781179 32165662))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12248377 20969792) (.lf 14383415 24621831)) (.spT (.lf 12188628 20847500) (.lf 14313252 24537635))) (.lf 18578595 31836997)) (.spT (.spC (.spT (.lf 12112458 20824431) (.lf 14223804 24380382)) (.spT (.lf 12042037 20721060) (.lf 14141108 24256337))) (.lf 18434014 31656271))) (.spC (.spT (.spC (.spT (.lf 12005497 20630355) (.lf 14098198 24265047)) (.spT (.lf 11917523 20450372) (.lf 13994890 24058429))) (.lf 18236878 31333729)) (.spT (.spC (.spT (.lf 11859627 20380437) (.lf 13926901 23970966)) (.spT (.lf 11790001 20278872) (.lf 13845139 23848322))) (.lf 18041737 31032146)))) (.spC (.spC (.spT (.spC (.spT (.lf 11730307 20195903) (.lf 13775039 23747280)) (.spT (.lf 11673363 20119526) (.lf 13708170 23653664))) (.lf 17887080 30853421)) (.spT (.spC (.spT (.lf 11605120 20018527) (.lf 13628031 23532003)) (.spT (.lf 11571220 19929267) (.lf 13588222 23432480))) (.lf 17747881 30635922))) (.spC (.spT (.spC (.spT (.lf 11484461 19785597) (.lf 13548489 23331490)) (.spT (.lf 11445322 19692143) (.lf 13502316 23225952))) (.lf 17644293 30393946)) (.spT (.spC (.spT (.lf 11406238 19550842) (.lf 13456207 23125147)) (.spT (.lf 11372854 19456280) (.lf 13416823 23020123))) (.lf 17558307 30153185)))))) = true) :=
  ⟨c4_B11_sub_40, c4_B11_sub_41, c4_B11_sub_42, c4_B11_sub_43, c4_B11_sub_44, c4_B11_sub_45, c4_B11_bot_s1_0, c4_B11_sub_47⟩
