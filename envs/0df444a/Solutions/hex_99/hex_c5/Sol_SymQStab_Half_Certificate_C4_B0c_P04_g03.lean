-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:50.50105+00:00
-- url     : https://prove2.me/submissions/dfd11be3-0195-4d3a-9970-8b5562e1f871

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_74_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38467258 38467258) (.lf 42648288 44091381)) (.spT (.lf 38350340 38350340) (.lf 48175082 48175082))) (.spC (.spT (.lf 38238170 38238170) (.lf 48087717 48087717)) (.spT (.lf 38130534 38130534) (.lf 48004714 48004714)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38027227 38027227) (.lf 47925877 47925877)) (.spT (.lf 37928060 37928060) (.lf 47851017 47851017))) (.spC (.spT (.lf 37832854 37832854) (.lf 47779960 47779960)) (.spT (.lf 37741438 37741438) (.lf 47712539 47712539)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37653652 37653652) (.lf 47648599 47648599)) (.spT (.lf 37569346 37569346) (.lf 47587990 47587990))) (.spC (.spT (.lf 37488375 37488375) (.lf 47530573 47530573)) (.spT (.lf 37410605 37410605) (.lf 47476217 47476217)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37335907 37335907) (.lf 47424795 47424795)) (.spT (.lf 37264159 37264159) (.lf 47376188 47376188))) (.spC (.spT (.lf 37195245 37195245) (.lf 47330286 47330286)) (.spT (.lf 37129058 37129058) (.lf 47286980 47286980)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37065491 37065491) (.lf 47246170 47246170)) (.spT (.lf 37004447 37004447) (.lf 47207758 47207758))) (.spC (.spT (.lf 36945831 36945831) (.lf 47171655 47171655)) (.spT (.lf 36889554 36889554) (.lf 47137772 47137772)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36835530 36835530) (.lf 47106027 47106027)) (.spT (.lf 36783679 36783679) (.lf 47076342 47076342))) (.spC (.spT (.lf 36733923 36733923) (.lf 47048640 47048640)) (.spT (.lf 36686188 36686188) (.lf 47022850 47022850)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36640403 36640403) (.lf 46998905 46998905)) (.spT (.lf 36596503 36596503) (.lf 46976739 46976739))) (.spC (.spT (.lf 36554421 36554421) (.lf 46956289 46956289)) (.spT (.lf 36514097 36514097) (.lf 46937496 46937496)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_74_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36475473 36475473) (.lf 46920304 46920304)) (.spT (.lf 36438491 36438491) (.lf 46904658 46904658))) (.spC (.spT (.lf 36403098 36403098) (.lf 46890507 46890507)) (.spT (.lf 36369244 36369244) (.lf 46877799 46877799)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_74 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38467258 38467258) (.lf 42648288 44091381)) (.spT (.lf 38350340 38350340) (.lf 48175082 48175082))) (.spC (.spT (.lf 38238170 38238170) (.lf 48087717 48087717)) (.spT (.lf 38130534 38130534) (.lf 48004714 48004714)))) (.spC (.spC (.spT (.lf 38027227 38027227) (.lf 47925877 47925877)) (.spT (.lf 37928060 37928060) (.lf 47851017 47851017))) (.spC (.spT (.lf 37832854 37832854) (.lf 47779960 47779960)) (.spT (.lf 37741438 37741438) (.lf 47712539 47712539))))) (.spC (.spC (.spC (.spT (.lf 37653652 37653652) (.lf 47648599 47648599)) (.spT (.lf 37569346 37569346) (.lf 47587990 47587990))) (.spC (.spT (.lf 37488375 37488375) (.lf 47530573 47530573)) (.spT (.lf 37410605 37410605) (.lf 47476217 47476217)))) (.spC (.spC (.spT (.lf 37335907 37335907) (.lf 47424795 47424795)) (.spT (.lf 37264159 37264159) (.lf 47376188 47376188))) (.spC (.spT (.lf 37195245 37195245) (.lf 47330286 47330286)) (.spT (.lf 37129058 37129058) (.lf 47286980 47286980)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37065491 37065491) (.lf 47246170 47246170)) (.spT (.lf 37004447 37004447) (.lf 47207758 47207758))) (.spC (.spT (.lf 36945831 36945831) (.lf 47171655 47171655)) (.spT (.lf 36889554 36889554) (.lf 47137772 47137772)))) (.spC (.spC (.spT (.lf 36835530 36835530) (.lf 47106027 47106027)) (.spT (.lf 36783679 36783679) (.lf 47076342 47076342))) (.spC (.spT (.lf 36733923 36733923) (.lf 47048640 47048640)) (.spT (.lf 36686188 36686188) (.lf 47022850 47022850))))) (.spC (.spC (.spC (.spT (.lf 36640403 36640403) (.lf 46998905 46998905)) (.spT (.lf 36596503 36596503) (.lf 46976739 46976739))) (.spC (.spT (.lf 36554421 36554421) (.lf 46956289 46956289)) (.spT (.lf 36514097 36514097) (.lf 46937496 46937496)))) (.spC (.spC (.spT (.lf 36475473 36475473) (.lf 46920304 46920304)) (.spT (.lf 36438491 36438491) (.lf 46904658 46904658))) (.spC (.spT (.lf 36403098 36403098) (.lf 46890507 46890507)) (.spT (.lf 36369244 36369244) (.lf 46877799 46877799))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0c_sub_74_p0 c4_B0c_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0c_sub_74_p2 c4_B0c_sub_74_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B0c_sub_74_p4 c4_B0c_sub_74_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B0c_sub_74_p6 c4_B0c_sub_74_p7)))

private theorem c4_B0c_sub_75_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35779353 36858582) (.lf 46866489 46866489)) (.spT (.lf 35761891 36841198) (.lf 46856530 46856530))) (.spC (.spT (.lf 35744438 36823823) (.lf 46847879 46847879)) (.spT (.lf 35726985 36726521) (.lf 46840493 46840493)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 35727002 36706567) (.lf 35727002 36706567)) (.lf 46834333 46834333)) (.spT (.spC (.lf 35709565 36689247) (.lf 35709565 36689247)) (.lf 46829360 46829360))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 35692129 36671928) (.lf 35692129 36671928)) (.lf 46825538 46825538)) (.spT (.spC (.lf 35612281 36651966) (.lf 35612281 36651966)) (.lf 46822829 46822829))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 35594909 36634701) (.lf 35594909 36634701)) (.lf 46821201 46821201)) (.spT (.spC (.lf 35594909 36617321) (.spT (.lf 33420227 33420227) (.lf 35594909 36599941))) (.lf 46820621 46820621))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33407804 33407804) (.lf 35577529 36582655)) (.spT (.lf 33395652 33395652) (.lf 35577529 36582655))) (.lf 46821057 46821057)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33383769 33383769) (.lf 35560157 36572372)) (.spT (.lf 33372150 33372150) (.lf 35560157 36555000))) (.lf 46822479 46822479)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33360791 33360791) (.lf 35542794 36552438)) (.spT (.lf 33349689 33349689) (.lf 35542794 36535066))) (.lf 46824858 46824858)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33338840 33338840) (.lf 35542794 36535066)) (.spT (.lf 33328241 33328241) (.lf 35525422 36517694))) (.lf 46828166 46828166)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33317888 33317888) (.lf 35508075 36517803)) (.spT (.lf 33307777 33307777) (.lf 35508075 36500439))) (.lf 46832375 46832375)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_75_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33297905 33297905) (.lf 35508075 36500439)) (.spT (.lf 33288270 33288270) (.lf 35490712 36483076))) (.lf 46837460 46837460)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_75 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 35779353 36858582) (.lf 46866489 46866489)) (.spT (.lf 35761891 36841198) (.lf 46856530 46856530))) (.spC (.spT (.lf 35744438 36823823) (.lf 46847879 46847879)) (.spT (.lf 35726985 36726521) (.lf 46840493 46840493)))) (.spC (.spC (.spT (.spC (.lf 35727002 36706567) (.lf 35727002 36706567)) (.lf 46834333 46834333)) (.spT (.spC (.lf 35709565 36689247) (.lf 35709565 36689247)) (.lf 46829360 46829360))) (.spC (.spT (.spC (.lf 35692129 36671928) (.lf 35692129 36671928)) (.lf 46825538 46825538)) (.spT (.spC (.lf 35612281 36651966) (.lf 35612281 36651966)) (.lf 46822829 46822829))))) (.spC (.spC (.spC (.spT (.spC (.lf 35594909 36634701) (.lf 35594909 36634701)) (.lf 46821201 46821201)) (.spT (.spC (.lf 35594909 36617321) (.spT (.lf 33420227 33420227) (.lf 35594909 36599941))) (.lf 46820621 46820621))) (.spC (.spT (.spC (.spT (.lf 33407804 33407804) (.lf 35577529 36582655)) (.spT (.lf 33395652 33395652) (.lf 35577529 36582655))) (.lf 46821057 46821057)) (.spT (.spC (.spT (.lf 33383769 33383769) (.lf 35560157 36572372)) (.spT (.lf 33372150 33372150) (.lf 35560157 36555000))) (.lf 46822479 46822479)))) (.spC (.spC (.spT (.spC (.spT (.lf 33360791 33360791) (.lf 35542794 36552438)) (.spT (.lf 33349689 33349689) (.lf 35542794 36535066))) (.lf 46824858 46824858)) (.spT (.spC (.spT (.lf 33338840 33338840) (.lf 35542794 36535066)) (.spT (.lf 33328241 33328241) (.lf 35525422 36517694))) (.lf 46828166 46828166))) (.spC (.spT (.spC (.spT (.lf 33317888 33317888) (.lf 35508075 36517803)) (.spT (.lf 33307777 33307777) (.lf 35508075 36500439))) (.lf 46832375 46832375)) (.spT (.spC (.spT (.lf 33297905 33297905) (.lf 35508075 36500439)) (.spT (.lf 33288270 33288270) (.lf 35490712 36483076))) (.lf 46837460 46837460)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B0c_sub_75_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) c4_B0c_sub_75_p1 c4_B0c_sub_75_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) c4_B0c_sub_75_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B0c_sub_75_p4 c4_B0c_sub_75_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B0c_sub_75_p6 c4_B0c_sub_75_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B0c_sub_75_p8 c4_B0c_sub_75_p9))))

private theorem c4_B0c_sub_76_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33278867 33278867) (.lf 35497784 36483150)) (.spT (.lf 33269693 33269693) (.lf 35480459 36465826))) (.lf 46843395 46843395)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33260746 33260746) (.lf 35480459 36465826)) (.spT (.lf 33252022 33252022) (.lf 35480459 36465826))) (.lf 46850158 46850158)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33243518 33243518) (.lf 35463135 36445893)) (.spT (.lf 33235232 33235232) (.lf 35463135 36445893))) (.lf 46857723 46857723)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33227160 33227160) (.lf 35463135 36445893)) (.spT (.lf 33219299 33219299) (.lf 35463135 36428568))) (.lf 46866070 46866070)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33211648 33211648) (.lf 35469870 36435381)) (.spT (.lf 33204202 33204202) (.lf 35452585 36418096))) (.lf 46875176 46875176)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33196959 33196959) (.lf 35435299 36418096)) (.spT (.lf 33189917 33189917) (.lf 35435299 36418096))) (.lf 46885021 46885021)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33183072 33183072) (.lf 35435299 36400810)) (.spT (.lf 33176423 33176423) (.lf 35435299 36400810))) (.lf 46895584 46895584)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33169967 33169967) (.lf 35435299 36400810)) (.spT (.lf 33163701 33163701) (.lf 35418014 36383525))) (.lf 46906846 46906846)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33157623 33157623) (.lf 35418005 36383526)) (.spT (.lf 33151730 33151730) (.lf 35418005 36383526))) (.lf 46918788 46918788)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33146021 33146021) (.lf 35418014 36380791)) (.spT (.lf 33140492 33140492) (.lf 35418014 36380791))) (.lf 46931392 46931392)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33135142 33135142) (.lf 35418014 36380791)) (.spT (.lf 33129967 33129967) (.lf 35400720 36363497))) (.lf 46944642 46944642)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33124967 33124967) (.lf 35400720 36363497)) (.spT (.lf 33120139 33120139) (.lf 35400720 36363497))) (.lf 46958519 46958519)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p12 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33115480 33115480) (.lf 35407289 36370019)) (.spT (.lf 33110989 33110989) (.lf 35407289 36370019))) (.lf 46973007 46973007)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p13 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33106663 33106663) (.lf 35390025 36352755)) (.spT (.lf 33102501 33102501) (.lf 35390025 36352755))) (.lf 46988092 46988092)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p14 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33098500 33098500) (.lf 35390025 36352755)) (.spT (.lf 33094658 33094658) (.lf 35390025 36352755))) (.lf 47003756 47003756)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_76_p15 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33090974 33090974) (.lf 35390034 36352677)) (.spT (.lf 33087446 33087446) (.lf 35390034 36352677))) (.lf 47019987 47019987)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_76 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33278867 33278867) (.lf 35497784 36483150)) (.spT (.lf 33269693 33269693) (.lf 35480459 36465826))) (.lf 46843395 46843395)) (.spT (.spC (.spT (.lf 33260746 33260746) (.lf 35480459 36465826)) (.spT (.lf 33252022 33252022) (.lf 35480459 36465826))) (.lf 46850158 46850158))) (.spC (.spT (.spC (.spT (.lf 33243518 33243518) (.lf 35463135 36445893)) (.spT (.lf 33235232 33235232) (.lf 35463135 36445893))) (.lf 46857723 46857723)) (.spT (.spC (.spT (.lf 33227160 33227160) (.lf 35463135 36445893)) (.spT (.lf 33219299 33219299) (.lf 35463135 36428568))) (.lf 46866070 46866070)))) (.spC (.spC (.spT (.spC (.spT (.lf 33211648 33211648) (.lf 35469870 36435381)) (.spT (.lf 33204202 33204202) (.lf 35452585 36418096))) (.lf 46875176 46875176)) (.spT (.spC (.spT (.lf 33196959 33196959) (.lf 35435299 36418096)) (.spT (.lf 33189917 33189917) (.lf 35435299 36418096))) (.lf 46885021 46885021))) (.spC (.spT (.spC (.spT (.lf 33183072 33183072) (.lf 35435299 36400810)) (.spT (.lf 33176423 33176423) (.lf 35435299 36400810))) (.lf 46895584 46895584)) (.spT (.spC (.spT (.lf 33169967 33169967) (.lf 35435299 36400810)) (.spT (.lf 33163701 33163701) (.lf 35418014 36383525))) (.lf 46906846 46906846))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33157623 33157623) (.lf 35418005 36383526)) (.spT (.lf 33151730 33151730) (.lf 35418005 36383526))) (.lf 46918788 46918788)) (.spT (.spC (.spT (.lf 33146021 33146021) (.lf 35418014 36380791)) (.spT (.lf 33140492 33140492) (.lf 35418014 36380791))) (.lf 46931392 46931392))) (.spC (.spT (.spC (.spT (.lf 33135142 33135142) (.lf 35418014 36380791)) (.spT (.lf 33129967 33129967) (.lf 35400720 36363497))) (.lf 46944642 46944642)) (.spT (.spC (.spT (.lf 33124967 33124967) (.lf 35400720 36363497)) (.spT (.lf 33120139 33120139) (.lf 35400720 36363497))) (.lf 46958519 46958519)))) (.spC (.spC (.spT (.spC (.spT (.lf 33115480 33115480) (.lf 35407289 36370019)) (.spT (.lf 33110989 33110989) (.lf 35407289 36370019))) (.lf 46973007 46973007)) (.spT (.spC (.spT (.lf 33106663 33106663) (.lf 35390025 36352755)) (.spT (.lf 33102501 33102501) (.lf 35390025 36352755))) (.lf 46988092 46988092))) (.spC (.spT (.spC (.spT (.lf 33098500 33098500) (.lf 35390025 36352755)) (.spT (.lf 33094658 33094658) (.lf 35390025 36352755))) (.lf 47003756 47003756)) (.spT (.spC (.spT (.lf 33090974 33090974) (.lf 35390034 36352677)) (.spT (.lf 33087446 33087446) (.lf 35390034 36352677))) (.lf 47019987 47019987)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p0 c4_B0c_sub_76_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p2 c4_B0c_sub_76_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p4 c4_B0c_sub_76_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p6 c4_B0c_sub_76_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p8 c4_B0c_sub_76_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p10 c4_B0c_sub_76_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p12 c4_B0c_sub_76_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B0c_sub_76_p14 c4_B0c_sub_76_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38467258 38467258) (.lf 42648288 44091381)) (.spT (.lf 38350340 38350340) (.lf 48175082 48175082))) (.spC (.spT (.lf 38238170 38238170) (.lf 48087717 48087717)) (.spT (.lf 38130534 38130534) (.lf 48004714 48004714)))) (.spC (.spC (.spT (.lf 38027227 38027227) (.lf 47925877 47925877)) (.spT (.lf 37928060 37928060) (.lf 47851017 47851017))) (.spC (.spT (.lf 37832854 37832854) (.lf 47779960 47779960)) (.spT (.lf 37741438 37741438) (.lf 47712539 47712539))))) (.spC (.spC (.spC (.spT (.lf 37653652 37653652) (.lf 47648599 47648599)) (.spT (.lf 37569346 37569346) (.lf 47587990 47587990))) (.spC (.spT (.lf 37488375 37488375) (.lf 47530573 47530573)) (.spT (.lf 37410605 37410605) (.lf 47476217 47476217)))) (.spC (.spC (.spT (.lf 37335907 37335907) (.lf 47424795 47424795)) (.spT (.lf 37264159 37264159) (.lf 47376188 47376188))) (.spC (.spT (.lf 37195245 37195245) (.lf 47330286 47330286)) (.spT (.lf 37129058 37129058) (.lf 47286980 47286980)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37065491 37065491) (.lf 47246170 47246170)) (.spT (.lf 37004447 37004447) (.lf 47207758 47207758))) (.spC (.spT (.lf 36945831 36945831) (.lf 47171655 47171655)) (.spT (.lf 36889554 36889554) (.lf 47137772 47137772)))) (.spC (.spC (.spT (.lf 36835530 36835530) (.lf 47106027 47106027)) (.spT (.lf 36783679 36783679) (.lf 47076342 47076342))) (.spC (.spT (.lf 36733923 36733923) (.lf 47048640 47048640)) (.spT (.lf 36686188 36686188) (.lf 47022850 47022850))))) (.spC (.spC (.spC (.spT (.lf 36640403 36640403) (.lf 46998905 46998905)) (.spT (.lf 36596503 36596503) (.lf 46976739 46976739))) (.spC (.spT (.lf 36554421 36554421) (.lf 46956289 46956289)) (.spT (.lf 36514097 36514097) (.lf 46937496 46937496)))) (.spC (.spC (.spT (.lf 36475473 36475473) (.lf 46920304 46920304)) (.spT (.lf 36438491 36438491) (.lf 46904658 46904658))) (.spC (.spT (.lf 36403098 36403098) (.lf 46890507 46890507)) (.spT (.lf 36369244 36369244) (.lf 46877799 46877799))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 35779353 36858582) (.lf 46866489 46866489)) (.spT (.lf 35761891 36841198) (.lf 46856530 46856530))) (.spC (.spT (.lf 35744438 36823823) (.lf 46847879 46847879)) (.spT (.lf 35726985 36726521) (.lf 46840493 46840493)))) (.spC (.spC (.spT (.spC (.lf 35727002 36706567) (.lf 35727002 36706567)) (.lf 46834333 46834333)) (.spT (.spC (.lf 35709565 36689247) (.lf 35709565 36689247)) (.lf 46829360 46829360))) (.spC (.spT (.spC (.lf 35692129 36671928) (.lf 35692129 36671928)) (.lf 46825538 46825538)) (.spT (.spC (.lf 35612281 36651966) (.lf 35612281 36651966)) (.lf 46822829 46822829))))) (.spC (.spC (.spC (.spT (.spC (.lf 35594909 36634701) (.lf 35594909 36634701)) (.lf 46821201 46821201)) (.spT (.spC (.lf 35594909 36617321) (.spT (.lf 33420227 33420227) (.lf 35594909 36599941))) (.lf 46820621 46820621))) (.spC (.spT (.spC (.spT (.lf 33407804 33407804) (.lf 35577529 36582655)) (.spT (.lf 33395652 33395652) (.lf 35577529 36582655))) (.lf 46821057 46821057)) (.spT (.spC (.spT (.lf 33383769 33383769) (.lf 35560157 36572372)) (.spT (.lf 33372150 33372150) (.lf 35560157 36555000))) (.lf 46822479 46822479)))) (.spC (.spC (.spT (.spC (.spT (.lf 33360791 33360791) (.lf 35542794 36552438)) (.spT (.lf 33349689 33349689) (.lf 35542794 36535066))) (.lf 46824858 46824858)) (.spT (.spC (.spT (.lf 33338840 33338840) (.lf 35542794 36535066)) (.spT (.lf 33328241 33328241) (.lf 35525422 36517694))) (.lf 46828166 46828166))) (.spC (.spT (.spC (.spT (.lf 33317888 33317888) (.lf 35508075 36517803)) (.spT (.lf 33307777 33307777) (.lf 35508075 36500439))) (.lf 46832375 46832375)) (.spT (.spC (.spT (.lf 33297905 33297905) (.lf 35508075 36500439)) (.spT (.lf 33288270 33288270) (.lf 35490712 36483076))) (.lf 46837460 46837460)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33278867 33278867) (.lf 35497784 36483150)) (.spT (.lf 33269693 33269693) (.lf 35480459 36465826))) (.lf 46843395 46843395)) (.spT (.spC (.spT (.lf 33260746 33260746) (.lf 35480459 36465826)) (.spT (.lf 33252022 33252022) (.lf 35480459 36465826))) (.lf 46850158 46850158))) (.spC (.spT (.spC (.spT (.lf 33243518 33243518) (.lf 35463135 36445893)) (.spT (.lf 33235232 33235232) (.lf 35463135 36445893))) (.lf 46857723 46857723)) (.spT (.spC (.spT (.lf 33227160 33227160) (.lf 35463135 36445893)) (.spT (.lf 33219299 33219299) (.lf 35463135 36428568))) (.lf 46866070 46866070)))) (.spC (.spC (.spT (.spC (.spT (.lf 33211648 33211648) (.lf 35469870 36435381)) (.spT (.lf 33204202 33204202) (.lf 35452585 36418096))) (.lf 46875176 46875176)) (.spT (.spC (.spT (.lf 33196959 33196959) (.lf 35435299 36418096)) (.spT (.lf 33189917 33189917) (.lf 35435299 36418096))) (.lf 46885021 46885021))) (.spC (.spT (.spC (.spT (.lf 33183072 33183072) (.lf 35435299 36400810)) (.spT (.lf 33176423 33176423) (.lf 35435299 36400810))) (.lf 46895584 46895584)) (.spT (.spC (.spT (.lf 33169967 33169967) (.lf 35435299 36400810)) (.spT (.lf 33163701 33163701) (.lf 35418014 36383525))) (.lf 46906846 46906846))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33157623 33157623) (.lf 35418005 36383526)) (.spT (.lf 33151730 33151730) (.lf 35418005 36383526))) (.lf 46918788 46918788)) (.spT (.spC (.spT (.lf 33146021 33146021) (.lf 35418014 36380791)) (.spT (.lf 33140492 33140492) (.lf 35418014 36380791))) (.lf 46931392 46931392))) (.spC (.spT (.spC (.spT (.lf 33135142 33135142) (.lf 35418014 36380791)) (.spT (.lf 33129967 33129967) (.lf 35400720 36363497))) (.lf 46944642 46944642)) (.spT (.spC (.spT (.lf 33124967 33124967) (.lf 35400720 36363497)) (.spT (.lf 33120139 33120139) (.lf 35400720 36363497))) (.lf 46958519 46958519)))) (.spC (.spC (.spT (.spC (.spT (.lf 33115480 33115480) (.lf 35407289 36370019)) (.spT (.lf 33110989 33110989) (.lf 35407289 36370019))) (.lf 46973007 46973007)) (.spT (.spC (.spT (.lf 33106663 33106663) (.lf 35390025 36352755)) (.spT (.lf 33102501 33102501) (.lf 35390025 36352755))) (.lf 46988092 46988092))) (.spC (.spT (.spC (.spT (.lf 33098500 33098500) (.lf 35390025 36352755)) (.spT (.lf 33094658 33094658) (.lf 35390025 36352755))) (.lf 47003756 47003756)) (.spT (.spC (.spT (.lf 33090974 33090974) (.lf 35390034 36352677)) (.spT (.lf 33087446 33087446) (.lf 35390034 36352677))) (.lf 47019987 47019987)))))) = true) :=
  ⟨c4_B0c_sub_74, c4_B0c_sub_75, c4_B0c_sub_76⟩
