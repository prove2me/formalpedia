-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:09.734776+00:00
-- url     : https://prove2.me/submissions/d96b0381-5a4f-4a35-9699-5ea4bb072ebc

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

private theorem c4_B2a_sub_23_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100643319 100643319) (.lf 107275116 128921492)) (.spT (.lf 100294041 100294041) (.lf 107118128 128502857))) (.spC (.spT (.lf 100024390 100024390) (.lf 107013571 128189239)) (.spT (.lf 99820630 99820630) (.lf 106961344 127928103)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_23_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99671877 99671877) (.lf 106961344 127771829)) (.spT (.lf 99569401 99569401) (.lf 107013571 127667374))) (.spC (.spT (.lf 99506128 99506128) (.lf 107118128 127562767)) (.spT (.lf 99476272 99476272) (.lf 107222786 127562767)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_23_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99475058 99475058) (.lf 107325661 127560618)) (.spT (.lf 99498518 99498518) (.lf 107483030 127560618))) (.spC (.spT (.lf 99543326 99543326) (.lf 107640655 127613100)) (.spT (.lf 99606681 99606681) (.lf 107798409 127718269)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_23_p3 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99686207 99686207) (.lf 108008646 127770752)) (.spT (.lf 99779879 99779879) (.lf 108219807 127929123))) (.spC (.spT (.lf 99885960 99885960) (.lf 108431381 128034910)) (.spT (.lf 100002957 100002957) (.lf 108643368 128193900)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_23 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 100643319 100643319) (.lf 107275116 128921492)) (.spT (.lf 100294041 100294041) (.lf 107118128 128502857))) (.spC (.spT (.lf 100024390 100024390) (.lf 107013571 128189239)) (.spT (.lf 99820630 99820630) (.lf 106961344 127928103)))) (.spC (.spC (.spT (.lf 99671877 99671877) (.lf 106961344 127771829)) (.spT (.lf 99569401 99569401) (.lf 107013571 127667374))) (.spC (.spT (.lf 99506128 99506128) (.lf 107118128 127562767)) (.spT (.lf 99476272 99476272) (.lf 107222786 127562767))))) (.spC (.spC (.spC (.spT (.lf 99475058 99475058) (.lf 107325661 127560618)) (.spT (.lf 99498518 99498518) (.lf 107483030 127560618))) (.spC (.spT (.lf 99543326 99543326) (.lf 107640655 127613100)) (.spT (.lf 99606681 99606681) (.lf 107798409 127718269)))) (.spC (.spC (.spT (.lf 99686207 99686207) (.lf 108008646 127770752)) (.spT (.lf 99779879 99779879) (.lf 108219807 127929123))) (.spC (.spT (.lf 99885960 99885960) (.lf 108431381 128034910)) (.spT (.lf 100002957 100002957) (.lf 108643368 128193900)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B2a_sub_23_p0 c4_B2a_sub_23_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B2a_sub_23_p2 c4_B2a_sub_23_p3))

private theorem c4_B2a_sub_24_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 169820826 206997565) (.lf 169820826 206997565)) (.lf 199422622 245947295)) (.spT (.spC (.lf 169003720 206238769) (.lf 169003720 206238769)) (.lf 200300706 246142425))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_24_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 170618278 206434608) (.lf 201282392 246533835)) (.spT (.lf 170830052 206987531) (.lf 202465247 247322404))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_24_p2 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 171745297 207459437) (.lf 203549982 248010410)) (.spT (.lf 172754574 208217952) (.lf 204746162 249007226))) (.spC (.spT (.lf 173854898 208859988) (.lf 206050249 249909062)) (.spT (.lf 174961170 209708209) (.lf 207361386 251018485)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_24 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 169820826 206997565) (.lf 169820826 206997565)) (.lf 199422622 245947295)) (.spT (.spC (.lf 169003720 206238769) (.lf 169003720 206238769)) (.lf 200300706 246142425))) (.spC (.spT (.lf 170618278 206434608) (.lf 201282392 246533835)) (.spT (.lf 170830052 206987531) (.lf 202465247 247322404)))) (.spC (.spC (.spT (.lf 171745297 207459437) (.lf 203549982 248010410)) (.spT (.lf 172754574 208217952) (.lf 204746162 249007226))) (.spC (.spT (.lf 173854898 208859988) (.lf 206050249 249909062)) (.spT (.lf 174961170 209708209) (.lf 207361386 251018485))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B2a_sub_24_p0 c4_B2a_sub_24_p1) c4_B2a_sub_24_p2)

private theorem c4_B2a_sub_25_p0 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 319958424 408049318) (.lf 319958424 408049318)) (.lf 379209984 491742146)) (.spT (.spC (.lf 324997140 411213094) (.lf 324997140 411213094)) (.lf 385181795 495847766))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_25_p1 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 329788663 415071109) (.lf 329788663 415071109)) (.lf 390860638 500571874)) (.spT (.spC (.lf 334270255 419002317) (.lf 334270255 419002317)) (.lf 396631218 505765396))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_25 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 319958424 408049318) (.lf 319958424 408049318)) (.lf 379209984 491742146)) (.spT (.spC (.lf 324997140 411213094) (.lf 324997140 411213094)) (.lf 385181795 495847766))) (.spC (.spT (.spC (.lf 329788663 415071109) (.lf 329788663 415071109)) (.lf 390860638 500571874)) (.spT (.spC (.lf 334270255 419002317) (.lf 334270255 419002317)) (.lf 396631218 505765396)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B2a_sub_25_p0 c4_B2a_sub_25_p1)

theorem c4_B2a_sub_26 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 612406199 847174206) (.lf 612406199 847174206)) (.lf 722469986 1036258148)) (.spT (.spC (.lf 630165836 863796016) (.lf 630165836 863796016)) (.lf 746863213 1056346688))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_27 :
    evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1036808988 1650377704) (.lf 1139154940 1877318727)) (.lf 1154945206 1885213861)) (.lf 1356265930 2372621929)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_29_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16821033 16821033) (.lf 17736882 20448239)) (.spT (.lf 16772219 16772219) (.lf 17693621 20396327))) (.spT (.lf 16699701 16699701) (.lf 17633393 20310243))) (.lf 28264733 28264733)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16604299 16604299) (.lf 17538967 20212491)) (.spT (.lf 16510342 16510342) (.lf 17461966 20109824))) (.lf 28095558 28095558)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p2 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16417794 16417794) (.lf 17377260 20013313)) (.spT (.lf 16326626 16326626) (.lf 17292327 19911393))) (.lf 27931955 27931955)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p3 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16236806 16236806) (.lf 17217008 19817502)) (.spT (.lf 16148305 16148305) (.lf 17141458 19733557))) (.lf 27773670 27773670)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p4 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16061093 16061093) (.lf 17057933 19632112)) (.spT (.lf 15975143 15975143) (.lf 16991560 19540849))) (.lf 27620469 27620469)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p5 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15890427 15890427) (.lf 16916995 19455951)) (.spT (.lf 15806919 15806919) (.lf 16834553 19357022))) (.lf 27472129 27472129)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p6 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15724593 15724593) (.lf 16760927 19272765)) (.spT (.lf 15643424 15643424) (.lf 16695391 19190844))) (.lf 27328440 27328440)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p7 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15563388 15563388) (.lf 16629854 19099555)) (.spT (.lf 15484461 15484461) (.lf 16548891 19018591))) (.lf 27189204 27189204)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p8 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15406621 15406621) (.lf 16484618 18929598)) (.spT (.lf 15329844 15329844) (.lf 16420538 18857507))) (.lf 27054235 27054235)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p9 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15254110 15254110) (.lf 16348448 18767276)) (.spT (.lf 15179397 15179397) (.lf 16284773 18687682))) (.lf 26923355 26923355)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p10 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15105684 15105684) (.lf 16221314 18613437)) (.spT (.lf 15032952 15032952) (.lf 16150064 18542187))) (.lf 26796399 26796399)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p11 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14961181 14961181) (.lf 16087192 18467798)) (.spT (.lf 14890353 14890353) (.lf 16024229 18389094))) (.lf 26673207 26673207)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p12 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14820448 14820448) (.lf 15977034 18304392)) (.spT (.lf 14751449 14751449) (.lf 15906959 18242104))) (.lf 26553631 26553631)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p13 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14683339 14683339) (.lf 15844180 18159892)) (.spT (.lf 14616099 14616099) (.lf 15790131 18098122))) (.lf 26437528 26437528)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p14 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14549715 14549715) (.lf 15743171 18038734)) (.spT (.lf 14484168 14484168) (.lf 15674257 17954505))) (.lf 26324764 26324764)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_29_p15 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14419445 14419445) (.lf 15620656 17887965)) (.spT (.lf 14355528 14355528) (.lf 15559698 17819387))) (.lf 26215211 26215211)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_29 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16821033 16821033) (.lf 17736882 20448239)) (.spT (.lf 16772219 16772219) (.lf 17693621 20396327))) (.spT (.lf 16699701 16699701) (.lf 17633393 20310243))) (.lf 28264733 28264733)) (.spT (.spC (.spT (.lf 16604299 16604299) (.lf 17538967 20212491)) (.spT (.lf 16510342 16510342) (.lf 17461966 20109824))) (.lf 28095558 28095558))) (.spC (.spT (.spC (.spT (.lf 16417794 16417794) (.lf 17377260 20013313)) (.spT (.lf 16326626 16326626) (.lf 17292327 19911393))) (.lf 27931955 27931955)) (.spT (.spC (.spT (.lf 16236806 16236806) (.lf 17217008 19817502)) (.spT (.lf 16148305 16148305) (.lf 17141458 19733557))) (.lf 27773670 27773670)))) (.spC (.spC (.spT (.spC (.spT (.lf 16061093 16061093) (.lf 17057933 19632112)) (.spT (.lf 15975143 15975143) (.lf 16991560 19540849))) (.lf 27620469 27620469)) (.spT (.spC (.spT (.lf 15890427 15890427) (.lf 16916995 19455951)) (.spT (.lf 15806919 15806919) (.lf 16834553 19357022))) (.lf 27472129 27472129))) (.spC (.spT (.spC (.spT (.lf 15724593 15724593) (.lf 16760927 19272765)) (.spT (.lf 15643424 15643424) (.lf 16695391 19190844))) (.lf 27328440 27328440)) (.spT (.spC (.spT (.lf 15563388 15563388) (.lf 16629854 19099555)) (.spT (.lf 15484461 15484461) (.lf 16548891 19018591))) (.lf 27189204 27189204))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15406621 15406621) (.lf 16484618 18929598)) (.spT (.lf 15329844 15329844) (.lf 16420538 18857507))) (.lf 27054235 27054235)) (.spT (.spC (.spT (.lf 15254110 15254110) (.lf 16348448 18767276)) (.spT (.lf 15179397 15179397) (.lf 16284773 18687682))) (.lf 26923355 26923355))) (.spC (.spT (.spC (.spT (.lf 15105684 15105684) (.lf 16221314 18613437)) (.spT (.lf 15032952 15032952) (.lf 16150064 18542187))) (.lf 26796399 26796399)) (.spT (.spC (.spT (.lf 14961181 14961181) (.lf 16087192 18467798)) (.spT (.lf 14890353 14890353) (.lf 16024229 18389094))) (.lf 26673207 26673207)))) (.spC (.spC (.spT (.spC (.spT (.lf 14820448 14820448) (.lf 15977034 18304392)) (.spT (.lf 14751449 14751449) (.lf 15906959 18242104))) (.lf 26553631 26553631)) (.spT (.spC (.spT (.lf 14683339 14683339) (.lf 15844180 18159892)) (.spT (.lf 14616099 14616099) (.lf 15790131 18098122))) (.lf 26437528 26437528))) (.spC (.spT (.spC (.spT (.lf 14549715 14549715) (.lf 15743171 18038734)) (.spT (.lf 14484168 14484168) (.lf 15674257 17954505))) (.lf 26324764 26324764)) (.spT (.spC (.spT (.lf 14419445 14419445) (.lf 15620656 17887965)) (.spT (.lf 14355528 14355528) (.lf 15559698 17819387))) (.lf 26215211 26215211)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p0 c4_B2a_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p2 c4_B2a_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p4 c4_B2a_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p6 c4_B2a_sub_29_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p8 c4_B2a_sub_29_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p10 c4_B2a_sub_29_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p12 c4_B2a_sub_29_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B2a_sub_29_p14 c4_B2a_sub_29_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 100643319 100643319) (.lf 107275116 128921492)) (.spT (.lf 100294041 100294041) (.lf 107118128 128502857))) (.spC (.spT (.lf 100024390 100024390) (.lf 107013571 128189239)) (.spT (.lf 99820630 99820630) (.lf 106961344 127928103)))) (.spC (.spC (.spT (.lf 99671877 99671877) (.lf 106961344 127771829)) (.spT (.lf 99569401 99569401) (.lf 107013571 127667374))) (.spC (.spT (.lf 99506128 99506128) (.lf 107118128 127562767)) (.spT (.lf 99476272 99476272) (.lf 107222786 127562767))))) (.spC (.spC (.spC (.spT (.lf 99475058 99475058) (.lf 107325661 127560618)) (.spT (.lf 99498518 99498518) (.lf 107483030 127560618))) (.spC (.spT (.lf 99543326 99543326) (.lf 107640655 127613100)) (.spT (.lf 99606681 99606681) (.lf 107798409 127718269)))) (.spC (.spC (.spT (.lf 99686207 99686207) (.lf 108008646 127770752)) (.spT (.lf 99779879 99779879) (.lf 108219807 127929123))) (.spC (.spT (.lf 99885960 99885960) (.lf 108431381 128034910)) (.spT (.lf 100002957 100002957) (.lf 108643368 128193900)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 169820826 206997565) (.lf 169820826 206997565)) (.lf 199422622 245947295)) (.spT (.spC (.lf 169003720 206238769) (.lf 169003720 206238769)) (.lf 200300706 246142425))) (.spC (.spT (.lf 170618278 206434608) (.lf 201282392 246533835)) (.spT (.lf 170830052 206987531) (.lf 202465247 247322404)))) (.spC (.spC (.spT (.lf 171745297 207459437) (.lf 203549982 248010410)) (.spT (.lf 172754574 208217952) (.lf 204746162 249007226))) (.spC (.spT (.lf 173854898 208859988) (.lf 206050249 249909062)) (.spT (.lf 174961170 209708209) (.lf 207361386 251018485))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 319958424 408049318) (.lf 319958424 408049318)) (.lf 379209984 491742146)) (.spT (.spC (.lf 324997140 411213094) (.lf 324997140 411213094)) (.lf 385181795 495847766))) (.spC (.spT (.spC (.lf 329788663 415071109) (.lf 329788663 415071109)) (.lf 390860638 500571874)) (.spT (.spC (.lf 334270255 419002317) (.lf 334270255 419002317)) (.lf 396631218 505765396)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 612406199 847174206) (.lf 612406199 847174206)) (.lf 722469986 1036258148)) (.spT (.spC (.lf 630165836 863796016) (.lf 630165836 863796016)) (.lf 746863213 1056346688))) = true) ∧
    (evalC4Tree fn4_B2a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1036808988 1650377704) (.lf 1139154940 1877318727)) (.lf 1154945206 1885213861)) (.lf 1356265930 2372621929)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16821033 16821033) (.lf 17736882 20448239)) (.spT (.lf 16772219 16772219) (.lf 17693621 20396327))) (.spT (.lf 16699701 16699701) (.lf 17633393 20310243))) (.lf 28264733 28264733)) (.spT (.spC (.spT (.lf 16604299 16604299) (.lf 17538967 20212491)) (.spT (.lf 16510342 16510342) (.lf 17461966 20109824))) (.lf 28095558 28095558))) (.spC (.spT (.spC (.spT (.lf 16417794 16417794) (.lf 17377260 20013313)) (.spT (.lf 16326626 16326626) (.lf 17292327 19911393))) (.lf 27931955 27931955)) (.spT (.spC (.spT (.lf 16236806 16236806) (.lf 17217008 19817502)) (.spT (.lf 16148305 16148305) (.lf 17141458 19733557))) (.lf 27773670 27773670)))) (.spC (.spC (.spT (.spC (.spT (.lf 16061093 16061093) (.lf 17057933 19632112)) (.spT (.lf 15975143 15975143) (.lf 16991560 19540849))) (.lf 27620469 27620469)) (.spT (.spC (.spT (.lf 15890427 15890427) (.lf 16916995 19455951)) (.spT (.lf 15806919 15806919) (.lf 16834553 19357022))) (.lf 27472129 27472129))) (.spC (.spT (.spC (.spT (.lf 15724593 15724593) (.lf 16760927 19272765)) (.spT (.lf 15643424 15643424) (.lf 16695391 19190844))) (.lf 27328440 27328440)) (.spT (.spC (.spT (.lf 15563388 15563388) (.lf 16629854 19099555)) (.spT (.lf 15484461 15484461) (.lf 16548891 19018591))) (.lf 27189204 27189204))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15406621 15406621) (.lf 16484618 18929598)) (.spT (.lf 15329844 15329844) (.lf 16420538 18857507))) (.lf 27054235 27054235)) (.spT (.spC (.spT (.lf 15254110 15254110) (.lf 16348448 18767276)) (.spT (.lf 15179397 15179397) (.lf 16284773 18687682))) (.lf 26923355 26923355))) (.spC (.spT (.spC (.spT (.lf 15105684 15105684) (.lf 16221314 18613437)) (.spT (.lf 15032952 15032952) (.lf 16150064 18542187))) (.lf 26796399 26796399)) (.spT (.spC (.spT (.lf 14961181 14961181) (.lf 16087192 18467798)) (.spT (.lf 14890353 14890353) (.lf 16024229 18389094))) (.lf 26673207 26673207)))) (.spC (.spC (.spT (.spC (.spT (.lf 14820448 14820448) (.lf 15977034 18304392)) (.spT (.lf 14751449 14751449) (.lf 15906959 18242104))) (.lf 26553631 26553631)) (.spT (.spC (.spT (.lf 14683339 14683339) (.lf 15844180 18159892)) (.spT (.lf 14616099 14616099) (.lf 15790131 18098122))) (.lf 26437528 26437528))) (.spC (.spT (.spC (.spT (.lf 14549715 14549715) (.lf 15743171 18038734)) (.spT (.lf 14484168 14484168) (.lf 15674257 17954505))) (.lf 26324764 26324764)) (.spT (.spC (.spT (.lf 14419445 14419445) (.lf 15620656 17887965)) (.spT (.lf 14355528 14355528) (.lf 15559698 17819387))) (.lf 26215211 26215211)))))) = true) :=
  ⟨c4_B2a_sub_23, c4_B2a_sub_24, c4_B2a_sub_25, c4_B2a_sub_26, c4_B2a_sub_27, c4_B2a_bot_s0_3, c4_B2a_sub_29⟩
